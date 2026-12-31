//! One Program kept alive with its checkers (tsgo's `compiler.Program` with
//! the checker pool of its project): the sources are parsed and bound once,
//! the checkers are initialized without checking a source, and each file is
//! checked when its diagnostics are first asked for. The query entry hands
//! the API checker to the caller, the emit entry the diagnostics checker or
//! a query checker as an emit session.
//!
//! The batch drivers expose the checker only to a scoped callback, because
//! the checker borrows the Program snapshot, the options and the module
//! provider. [`LiveChecker`] owns those values and the checker that borrows
//! them together, so a project system can keep a Program between requests.
//! It uses no thread of its own: requests on several threads share it, and
//! each waits only for the checker it takes (tsgo's pool hands a checker to
//! one request at a time).

use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};

use self_cell::self_cell;
use tsc_diagnostics::{Diagnostic, DiagnosticCategory, DiagnosticList};
use tsc_types::{IdentityDomain, JsStr, JsString};

use crate::emit::CheckerSession;
use crate::program::{
    BoundDocument, DocumentAddress, DocumentRegistry, EphemeralDocumentStore, ProgramBinder,
    ProgramFileFacts, ProgramFileId, ProgramSnapshot,
};
use crate::state::CheckerState;
use crate::{
    bind_sources_in_program_order, globals, init_checker_state, lib_bundle, parse_program_inputs,
    program_file_id, reserve_type_tables, semantic_diagnostics_for_program_file,
    syntactic_file_rows, syntactic_rows_of_sources, validate_authoritative_metadata,
    AuthoritativeModuleFailure, AuthoritativeModuleProvider, AuthoritativeProviderSource,
    AuthoritativeRun, AuthoritativeSourceMetadata, CheckWorkCounters, CompilerOptions,
    DiagnosticSchedule, HostFacts, InputFile, LibraryPrefixCompletion, ParsedProgramInputs,
    SharedDocument, WorkerBudget,
};

/// The owned inputs of a [`LiveChecker`]: the Program's library and source
/// files with their authoritative metadata, as the batch drivers take them.
pub struct LiveCheckerInputs {
    pub libs: Vec<InputFile>,
    pub files: Vec<InputFile>,
    pub lib_metadata: Vec<AuthoritativeSourceMetadata>,
    pub file_metadata: Vec<AuthoritativeSourceMetadata>,
    pub options: CompilerOptions,
    pub current_directory: JsString,
    /// How many of `files`, at their end, are not the Program's source files
    /// ([`ProgramFileFacts::OUTSIDE_PROGRAM`]).
    pub files_outside_program: usize,
}

/// What the checker borrows, owned.
struct LiveOwner {
    identity_domain: IdentityDomain,
    snapshot: ProgramSnapshot,
    options: CompilerOptions,
    provider: Box<dyn AuthoritativeModuleProvider + Send>,
    /// Shared by the Programs that differ in the text of a file.
    metadata: Arc<crate::AuthoritativeSources>,
    host: HostFacts,
    lib_count: usize,
    /// The syntactic rows of every Program source (after the libraries).
    syntactic: Vec<DiagnosticList>,
    /// The Program's preparation diagnostics.
    program_diagnostics: Vec<Diagnostic>,
    materialized_program_diagnostics: OnceLock<DiagnosticList>,
}

impl LiveOwner {
    fn program_diagnostics(&self) -> &[Diagnostic] {
        self.materialized_program_diagnostics.get_or_init(|| {
            let mut rows = self.program_diagnostics.clone();
            for (token, mut row) in self.provider.include_processor_diagnostics() {
                if let Some(metadata) = self
                    .metadata
                    .files
                    .iter()
                    .find(|metadata| metadata.token == token)
                {
                    row.file_name = Some(metadata.file_name.clone());
                    rows.push(row);
                }
            }
            rows
        })
    }
}

/// The checkers, each with one user at a time.
struct LiveState<'a> {
    /// The diagnostics checker (tsgo's pool `CheckerLifetimeDiagnostics`),
    /// created by the first request for diagnostics: what reads only the
    /// files, or takes another checker, does not wait for it.
    diagnostics: Mutex<Option<DiagnosticsChecker<'a>>>,
    /// The API checker (tsgo `CheckerLifetimeAPI`, the pool's persistent
    /// checker): the queries' own checker, created by the first query, so a
    /// query never changes what the diagnostics checker reports.
    api: Mutex<Option<CheckerState<'a>>>,
    /// The query checkers (tsgo `CheckerLifetimeTemporary`): the language
    /// service's requests and the emit take them, so their checks never
    /// change what the diagnostics checker reports.
    query: QueryCheckers<'a>,
}

/// How many query checkers a Program has at most: tsgo's pool has four
/// checkers by default, one of them for the diagnostics.
const MAX_QUERY_CHECKERS: usize = 3;

/// Checkers for requests that may run at the same time. A request takes the
/// idle one released last, which has checked most of what the next request
/// asks for; it makes one when all are taken, and waits when there are
/// [`MAX_QUERY_CHECKERS`].
struct QueryCheckers<'a> {
    pool: Mutex<QueryPool<'a>>,
    released: Condvar,
}

struct QueryPool<'a> {
    idle: Vec<CheckerSession<'a>>,
    /// The idle checkers and the taken ones.
    made: usize,
}

/// A query checker while a request has it. It goes back to the pool in the
/// end, also when the request panics.
struct TakenChecker<'p, 'a> {
    /// None until it is made.
    session: Option<CheckerSession<'a>>,
    checkers: &'p QueryCheckers<'a>,
}

impl<'a> QueryCheckers<'a> {
    fn new() -> Self {
        Self {
            pool: Mutex::new(QueryPool {
                idle: Vec::new(),
                made: 0,
            }),
            released: Condvar::new(),
        }
    }

    fn with<T>(&self, owner: &'a LiveOwner, run: impl FnOnce(&CheckerSession<'a>) -> T) -> T {
        let mut pool = lock(&self.pool);
        let session = loop {
            if let Some(session) = pool.idle.pop() {
                break Some(session);
            }
            if pool.made < MAX_QUERY_CHECKERS {
                pool.made += 1;
                break None;
            }
            pool = self
                .released
                .wait(pool)
                .unwrap_or_else(PoisonError::into_inner);
        };
        drop(pool);
        let mut taken = TakenChecker {
            session,
            checkers: self,
        };
        run(taken
            .session
            .get_or_insert_with(|| CheckerSession::from_checked_state(new_checker_state(owner))))
    }
}

impl Drop for TakenChecker<'_, '_> {
    fn drop(&mut self) {
        let mut pool = lock(&self.checkers.pool);
        match self.session.take() {
            Some(session) => pool.idle.push(session),
            // Its initialization panicked: another may be made for it.
            None => pool.made -= 1,
        }
        drop(pool);
        self.checkers.released.notify_one();
    }
}

/// The diagnostics checker and the files it has checked.
struct DiagnosticsChecker<'a> {
    /// A session so that it lends the declaration diagnostics its emit
    /// resolver.
    session: CheckerSession<'a>,
    checked: Vec<bool>,
}

impl<'a> DiagnosticsChecker<'a> {
    fn new(owner: &'a LiveOwner) -> Self {
        let state = new_checker_state(owner);
        let file_count = state.binder.file_count();
        Self {
            session: CheckerSession::from_checked_state(state),
            checked: vec![false; file_count],
        }
    }

    fn check_file(&mut self, file: usize) -> Result<(), AuthoritativeModuleFailure> {
        if self.checked.get(file).copied().unwrap_or(true) {
            return Ok(());
        }
        self.checked[file] = true;
        let mut state = self.session.state();
        if !state.skip_type_checking_file(program_file_id(file)) {
            state.check_source_file(file);
        }
        match state.take_authoritative_module_failure() {
            Some(failure) => Err(failure),
            None => Ok(()),
        }
    }
}

/// A checker, for one request. A request that panicked while holding it
/// leaves it to the next one, as `CheckerSession::state` does.
fn lock<T>(checker: &Mutex<T>) -> MutexGuard<'_, T> {
    checker.lock().unwrap_or_else(PoisonError::into_inner)
}

self_cell!(
    struct LiveCell {
        owner: LiveOwner,

        #[not_covariant]
        dependent: LiveState,
    }
);

/// One Program and its checker, owned together.
pub struct LiveChecker {
    live: Live,
}

enum Live {
    /// A Program without files has no checker, as in the batch drivers.
    Empty {
        options: Box<CompilerOptions>,
        program_diagnostics: Vec<Diagnostic>,
    },
    Checked(LiveCell),
}

impl LiveChecker {
    /// Parse and bind the Program's sources: the on-demand schedule of the
    /// batch drivers, kept instead of handed to a callback. Each checker is
    /// initialized by its first use (globals merged, no source checked).
    /// With `documents` (tsgo's parse cache), a source whose text and
    /// address a Program already holds is that document, and a new one is
    /// recorded there.
    pub fn new(
        inputs: LiveCheckerInputs,
        provider: Box<dyn AuthoritativeModuleProvider + Send>,
        workers: WorkerBudget,
        documents: Option<&DocumentRegistry>,
    ) -> Result<Self, AuthoritativeModuleFailure> {
        let LiveCheckerInputs {
            libs,
            files,
            lib_metadata,
            file_metadata,
            options,
            current_directory,
            files_outside_program,
        } = inputs;
        validate_authoritative_metadata(&libs, &lib_metadata, "library")?;
        validate_authoritative_metadata(&files, &file_metadata, "program")?;
        let mut seen_tokens = rustc_hash::FxHashSet::default();
        for source in lib_metadata.iter().chain(&file_metadata) {
            if !seen_tokens.insert(source.token) {
                return Err(AuthoritativeModuleFailure::InvalidMetadata {
                    detail: format!(
                        "authoritative source token {} occurs more than once",
                        source.token.0
                    ),
                });
            }
        }
        // A Program source shadows the library of the same name, as in the
        // batch drivers.
        let fixture_names: rustc_hash::FxHashSet<JsStr<'_>> = files
            .iter()
            .filter(|file| !file.host_only)
            .map(|file| file.name.as_js())
            .collect();
        let mut effective_libs = Vec::new();
        let mut effective_lib_metadata = Vec::new();
        for (lib, metadata) in libs.iter().zip(&lib_metadata) {
            if !fixture_names.contains(&lib.name.as_js()) {
                effective_libs.push(lib);
                effective_lib_metadata.push(metadata.clone());
            }
        }
        let bundle = (!effective_libs.is_empty()).then(|| lib_bundle(&effective_libs));
        let lib_documents = bundle.map_or(&[][..], |bundle| bundle.documents);
        let identity_domain = bundle
            .map(|bundle| bundle.identity_domain.clone())
            .or_else(|| documents.map(|documents| documents.identity_domain().clone()))
            .unwrap_or_else(IdentityDomain::new);

        let mut work_counters = CheckWorkCounters::default();
        let ParsedProgramInputs {
            program_sources,
            shared_documents,
            authoritative_program_metadata,
            program_diagnostics,
            host,
        } = {
            let run = on_demand_run(
                &*provider,
                effective_lib_metadata.clone(),
                file_metadata.clone(),
            );
            parse_program_inputs(
                &libs,
                &files,
                files_outside_program,
                &options,
                current_directory.as_js(),
                &identity_domain,
                Some(&run),
                &mut work_counters,
                workers,
                documents,
            )
        };

        if lib_documents.is_empty() && program_sources.is_empty() {
            return Ok(Self {
                live: Live::Empty {
                    options: Box::new(options),
                    program_diagnostics,
                },
            });
        }
        let lib_count = lib_documents.len();
        let mut document_store = EphemeralDocumentStore::with_documents(
            identity_domain.clone(),
            lib_documents.iter().cloned(),
        );
        let program_source_count = program_sources.len();
        publish_sources(
            &mut document_store,
            program_sources,
            &shared_documents,
            workers,
            documents,
        );
        let mut file_facts = crate::program_file_facts(
            ProgramFileFacts::DEFAULT_LIBRARY,
            lib_count,
            program_source_count,
            &authoritative_program_metadata,
        );
        let outside_start = file_facts.len().saturating_sub(files_outside_program);
        for facts in &mut file_facts[outside_start..] {
            *facts = ProgramFileFacts::OUTSIDE_PROGRAM;
        }
        let snapshot = document_store
            .into_snapshot_with_file_facts(file_facts)
            .expect("program snapshot identity allocation failed");
        let syntactic = syntactic_file_rows(&snapshot, lib_count, &options)
            .into_iter()
            .map(|passes| passes.syntactic)
            .collect();
        let mut metadata = effective_lib_metadata;
        metadata.extend(authoritative_program_metadata);
        let metadata = Arc::new(crate::AuthoritativeSources::new(&snapshot, metadata));
        Ok(Self::over(LiveOwner {
            identity_domain,
            snapshot,
            options,
            provider,
            metadata,
            host,
            lib_count,
            syntactic,
            program_diagnostics,
            materialized_program_diagnostics: OnceLock::new(),
        }))
    }

    fn over(owner: LiveOwner) -> Self {
        Self {
            live: Live::Checked(LiveCell::new(owner, |_| LiveState {
                diagnostics: Mutex::new(None),
                api: Mutex::new(None),
                query: QueryCheckers::new(),
            })),
        }
    }

    /// tsgo `ReuseProgram`: the checker of the Program that has other texts
    /// for `files` and is this one's otherwise, `provider` its provider.
    /// Only `files` are read; what the other files give is shared. `None`
    /// when a file's text gives more than its document and its rows, and the
    /// checker is to be made of all inputs: a library, a JSON file (a
    /// manifest's text decides modes and specifiers) and a file with path
    /// references (the missing ones are the Program's rows).
    pub fn with_replaced_files(
        &self,
        files: Vec<(InputFile, AuthoritativeSourceMetadata)>,
        provider: Box<dyn AuthoritativeModuleProvider + Send>,
        workers: WorkerBudget,
        documents: Option<&DocumentRegistry>,
    ) -> Option<Self> {
        let Live::Checked(cell) = &self.live else {
            return None;
        };
        let owner = cell.borrow_owner();
        if owner.metadata.invalid.is_some() {
            return None;
        }
        let mut indexes = Vec::with_capacity(files.len());
        for (file, metadata) in &files {
            let index = owner.metadata.file_index(metadata.token)?;
            let replaced = owner.snapshot.document(index).source();
            if index < owner.lib_count
                || owner.metadata.files[index] != *metadata
                || file.name.ends_with(".json")
                || !replaced.referenced_files.is_empty()
            {
                return None;
            }
            indexes.push(index);
        }
        let (files, metadata): (Vec<_>, Vec<_>) = files.into_iter().unzip();
        let ParsedProgramInputs {
            program_sources,
            shared_documents,
            ..
        } = parse_program_inputs(
            &[],
            &files,
            0,
            &owner.options,
            owner.host.current_directory.as_js(),
            &owner.identity_domain,
            Some(&on_demand_run(&*provider, Vec::new(), metadata)),
            &mut CheckWorkCounters::default(),
            workers,
            documents,
        );
        if program_sources.len() != indexes.len() {
            return None;
        }
        let mut replaced = EphemeralDocumentStore::new(owner.identity_domain.clone());
        publish_sources(
            &mut replaced,
            program_sources,
            &shared_documents,
            workers,
            documents,
        );
        let mut syntactic = owner.syntactic.clone();
        let sources = replaced
            .documents()
            .iter()
            .map(|document| document.source());
        let rows = syntactic_rows_of_sources(sources, &owner.options);
        for (&index, rows) in indexes.iter().zip(rows) {
            syntactic[index - owner.lib_count] = rows.syntactic;
        }
        let mut host = owner.host.clone();
        host.module_specifier_host = Arc::default();
        for file in &files {
            host.input_snapshots.replace(
                CheckerState::normalize_program_path(&file.name, ""),
                Arc::clone(file.snapshot()),
            );
        }
        Some(Self::over(LiveOwner {
            identity_domain: owner.identity_domain.clone(),
            snapshot: owner
                .snapshot
                .with_replaced_documents(indexes.into_iter().zip(replaced.documents().to_vec())),
            options: owner.options.clone(),
            provider,
            metadata: Arc::clone(&owner.metadata),
            host,
            lib_count: owner.lib_count,
            syntactic,
            program_diagnostics: owner.program_diagnostics.clone(),
            materialized_program_diagnostics: OnceLock::new(),
        }))
    }

    /// The parsed and bound document of the file at `index` (libraries
    /// first); a Program built again over a [`DocumentRegistry`] has the
    /// same one for a file that did not change.
    pub fn document(&self, index: usize) -> Option<&Arc<BoundDocument>> {
        match &self.live {
            Live::Empty { .. } => None,
            Live::Checked(cell) => cell.borrow_owner().snapshot.documents().get(index),
        }
    }

    /// The index of the file named `file_name` (as the Program spells it).
    pub fn file_index(&self, file_name: JsStr<'_>) -> Option<usize> {
        match &self.live {
            Live::Empty { .. } => None,
            Live::Checked(cell) => cell.borrow_owner().snapshot.file_index(file_name),
        }
    }

    /// The name of the file at `index` (libraries first).
    pub fn file_name(&self, index: usize) -> Option<JsStr<'_>> {
        match &self.live {
            Live::Empty { .. } => None,
            Live::Checked(cell) => cell
                .borrow_owner()
                .snapshot
                .documents()
                .get(index)
                .map(|document| document.source().file_name.as_js()),
        }
    }

    pub fn options(&self) -> &CompilerOptions {
        match &self.live {
            Live::Empty { options, .. } => options,
            Live::Checked(cell) => &cell.borrow_owner().options,
        }
    }

    /// The number of files, libraries included.
    pub fn file_count(&self) -> usize {
        match &self.live {
            Live::Empty { .. } => 0,
            Live::Checked(cell) => cell.borrow_owner().snapshot.documents().len(),
        }
    }

    /// The number of library files at the start of the Program.
    pub fn lib_count(&self) -> usize {
        match &self.live {
            Live::Empty { .. } => 0,
            Live::Checked(cell) => cell.borrow_owner().lib_count,
        }
    }

    /// The Program's preparation diagnostics (the loader's program rows).
    pub fn program_diagnostics(&self) -> &[Diagnostic] {
        match &self.live {
            Live::Empty {
                program_diagnostics,
                ..
            } => program_diagnostics,
            Live::Checked(cell) => cell.borrow_owner().program_diagnostics(),
        }
    }

    /// The syntactic rows of a Program source (`file` counts the libraries;
    /// a library has none here, as in the batch drivers).
    pub fn syntactic_diagnostics(&self, file: usize) -> &[Diagnostic] {
        let Live::Checked(cell) = &self.live else {
            return &[];
        };
        let owner = cell.borrow_owner();
        file.checked_sub(owner.lib_count)
            .and_then(|index| owner.syntactic.get(index))
            .map_or(&[][..], Vec::as_slice)
    }

    /// The authoritative token of the file at `index` (libraries first):
    /// the prepared program's identity of the source.
    pub fn source_token(&self, index: usize) -> Option<crate::AuthoritativeSourceToken> {
        let Live::Checked(cell) = &self.live else {
            return None;
        };
        let owner = cell.borrow_owner();
        let metadata = owner.metadata.files.get(index)?;
        let document = owner.snapshot.documents().get(index)?;
        (metadata.file_name == document.source().file_name).then_some(metadata.token)
    }

    /// The binder's rows of the file at `index` (libraries first; tsgo
    /// `SourceFile.BindDiagnostics`).
    pub fn bind_diagnostics(&self, index: usize) -> &[Diagnostic] {
        self.document(index)
            .map_or(&[][..], |document| &document.data.bind_diagnostics)
    }

    /// Check `file` on the diagnostics checker unless it has been checked
    /// (tsgo's `getSemanticDiagnosticsForFile`). An index past the Program's
    /// files checks nothing.
    pub fn check_file(&self, file: usize) -> Result<(), AuthoritativeModuleFailure> {
        let Live::Checked(cell) = &self.live else {
            return Ok(());
        };
        cell.with_dependent(|owner, live| {
            lock(&live.diagnostics)
                .get_or_insert_with(|| DiagnosticsChecker::new(owner))
                .check_file(file)
        })
    }

    /// The semantic rows of `file`, checking it first. A file the options
    /// skip (`skipLibCheck`, a JavaScript file without `checkJs`) has none,
    /// and the checker's global rows are no file's (tsgo
    /// `getBindAndCheckDiagnosticsWithChecker` without the deferred
    /// globals; [`Self::global_diagnostics`] has them).
    pub fn semantic_diagnostics(
        &self,
        file: usize,
    ) -> Result<DiagnosticList, AuthoritativeModuleFailure> {
        let Live::Checked(cell) = &self.live else {
            return Ok(Vec::new());
        };
        cell.with_dependent(|owner, live| {
            let mut checker = lock(&live.diagnostics);
            let checker = checker.get_or_insert_with(|| DiagnosticsChecker::new(owner));
            checker.check_file(file)?;
            let state = checker.session.state();
            if file >= checker.checked.len() || state.skip_type_checking_file(program_file_id(file))
            {
                return Ok(Vec::new());
            }
            Ok(semantic_diagnostics_for_program_file(
                &state,
                file,
                &[],
                owner.program_diagnostics(),
                &owner.options,
            ))
        })
    }

    /// tsgo `GetSemanticDiagnostics(nil)` on the checker of `lifetime`:
    /// each file checked and its rows taken in turn, sorted and
    /// deduplicated.
    pub fn program_semantic_diagnostics(
        &self,
        lifetime: CheckerLifetime,
    ) -> Result<DiagnosticList, AuthoritativeModuleFailure> {
        let mut diagnostics = Vec::new();
        if lifetime == CheckerLifetime::Diagnostics {
            for file in 0..self.file_count() {
                diagnostics.extend(self.semantic_diagnostics(file)?);
            }
        } else if let Live::Checked(cell) = &self.live {
            cell.with_dependent(|owner, live| {
                live.with_session(owner, lifetime, |session| {
                    let mut state = session.state();
                    for file in 0..state.binder.file_count() {
                        if state.skip_type_checking_file(program_file_id(file)) {
                            continue;
                        }
                        state.check_source_file(file);
                        if let Some(failure) = state.take_authoritative_module_failure() {
                            return Err(failure);
                        }
                        diagnostics.extend(semantic_diagnostics_for_program_file(
                            &state,
                            file,
                            &[],
                            owner.program_diagnostics(),
                            &owner.options,
                        ));
                    }
                    Ok(())
                })
            })?;
        }
        tsc_diagnostics::sort_and_dedupe_diagnostics(&mut diagnostics);
        Ok(diagnostics)
    }

    /// The suggestion rows of `file`, checking it first.
    pub fn suggestion_diagnostics(
        &self,
        file: usize,
    ) -> Result<DiagnosticList, AuthoritativeModuleFailure> {
        let Live::Checked(cell) = &self.live else {
            return Ok(Vec::new());
        };
        cell.with_dependent(|owner, live| {
            let mut checker = lock(&live.diagnostics);
            let checker = checker.get_or_insert_with(|| DiagnosticsChecker::new(owner));
            checker.check_file(file)?;
            let state = checker.session.state();
            if file >= checker.checked.len() || state.skip_type_checking_file(program_file_id(file))
            {
                return Ok(Vec::new());
            }
            let source = state.binder.source(file);
            let mut suggestions = state
                .diagnostics
                .iter()
                .filter(|diagnostic| {
                    diagnostic.file_name.as_ref() == Some(&source.file_name)
                        && diagnostic.category() == DiagnosticCategory::Suggestion
                })
                .cloned()
                .collect();
            // tsgo `filterAndSortDiagnostics`.
            crate::drop_unnecessary_in_synthesized_code(source, &mut suggestions);
            Ok(suggestions)
        })
    }

    /// The global rows the checker has published so far, sorted and
    /// deduplicated (tsgo `getGlobalDiagnostics`); a Program without files
    /// reports the global types it lacks.
    pub fn global_diagnostics(&self) -> DiagnosticList {
        match &self.live {
            Live::Empty { options, .. } => globals::missing_init_global_type_diagnostics(options),
            Live::Checked(cell) => cell.with_dependent(|owner, live| {
                lock(&live.diagnostics)
                    .get_or_insert_with(|| DiagnosticsChecker::new(owner))
                    .session
                    .get_global_diagnostics()
            }),
        }
    }

    /// tsgo's project `checkerPool.GetGlobalDiagnostics`: the global rows
    /// the diagnostics checker has found, none before its first use (tsgo
    /// makes it on demand and takes its rows when a request releases it).
    pub fn global_diagnostics_so_far(&self) -> DiagnosticList {
        match &self.live {
            Live::Empty { .. } => Vec::new(),
            Live::Checked(cell) => cell.with_dependent(|_, live| {
                lock(&live.diagnostics)
                    .as_ref()
                    .filter(|checker| checker.checked.iter().any(|&checked| checked))
                    .map(|checker| checker.session.get_global_diagnostics())
                    .unwrap_or_default()
            }),
        }
    }

    /// Run `query` over the API checker (tsgo's persistent checker for the
    /// API's types, symbols, signatures and node builder), created by the
    /// first query and kept apart from the diagnostics checker; none for a
    /// Program without files.
    pub fn with_checker<T>(&self, query: impl FnOnce(&mut CheckerState<'_>) -> T) -> Option<T> {
        match &self.live {
            Live::Empty { .. } => None,
            Live::Checked(cell) => Some(cell.with_dependent(|owner, live| {
                query(lock(&live.api).get_or_insert_with(|| new_checker_state(owner)))
            })),
        }
    }

    /// Run `query` over the Program's parsed and bound files, which no
    /// checker is needed (or waited) for; none for a Program without files.
    pub fn with_files<T>(&self, query: impl FnOnce(&ProgramBinder<'_>) -> T) -> Option<T> {
        match &self.live {
            Live::Empty { .. } => None,
            Live::Checked(cell) => Some(query(&ProgramBinder::from_snapshot(
                &cell.borrow_owner().snapshot,
            ))),
        }
    }

    /// Run `query` over the diagnostics checker itself: the only checker of
    /// a Program nothing asks diagnostics of (tsgo's `checker.NewChecker`
    /// over the auto-import registry's alias resolver); none for a Program
    /// without files.
    pub fn with_diagnostics_checker<T>(
        &self,
        query: impl FnOnce(&mut CheckerState<'_>) -> T,
    ) -> Option<T> {
        self.with_session(CheckerLifetime::Diagnostics, |_, session| {
            query(&mut session.state())
        })
    }

    /// Run `query` over a query checker (tsgo's pool
    /// `CheckerLifetimeTemporary`, the language service's requests); none
    /// for a Program without files.
    pub fn with_query_checker<T>(
        &self,
        query: impl FnOnce(&mut CheckerState<'_>) -> T,
    ) -> Option<T> {
        self.with_session(CheckerLifetime::Temporary, |_, session| {
            query(&mut session.state())
        })
    }

    /// Run `operation` over the Program's snapshot and its checker of
    /// `lifetime` as an emit session; none for a Program without files,
    /// which has no checker.
    pub fn with_session<T>(
        &self,
        lifetime: CheckerLifetime,
        operation: impl FnOnce(&ProgramSnapshot, &CheckerSession<'_>) -> T,
    ) -> Option<T> {
        match &self.live {
            Live::Empty { .. } => None,
            Live::Checked(cell) => Some(cell.with_dependent(|owner, live| {
                live.with_session(owner, lifetime, |session| {
                    operation(&owner.snapshot, session)
                })
            })),
        }
    }

    /// The Program file id of the file at `index` (libraries first).
    pub fn file_id(index: usize) -> ProgramFileId {
        program_file_id(index)
    }
}

/// tsgo `core.CheckerLifetime`: which checker of the Program's pool a
/// request takes besides the queries' ([`LiveChecker::with_checker`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckerLifetime {
    /// The diagnostics checker (the diagnostics requests).
    Diagnostics,
    /// A query checker (the language service and the emit).
    Temporary,
}

impl<'a> LiveState<'a> {
    /// Run `operation` over the Program's checker of `lifetime` as an emit
    /// session, created by its first use.
    fn with_session<T>(
        &self,
        owner: &'a LiveOwner,
        lifetime: CheckerLifetime,
        operation: impl FnOnce(&CheckerSession<'a>) -> T,
    ) -> T {
        match lifetime {
            CheckerLifetime::Diagnostics => operation(
                &lock(&self.diagnostics)
                    .get_or_insert_with(|| DiagnosticsChecker::new(owner))
                    .session,
            ),
            CheckerLifetime::Temporary => self.query.with(owner, operation),
        }
    }
}

/// The run of a Program kept for requests: a file is checked when its rows
/// are first asked for.
fn on_demand_run(
    provider: &dyn AuthoritativeModuleProvider,
    lib_metadata: Vec<AuthoritativeSourceMetadata>,
    file_metadata: Vec<AuthoritativeSourceMetadata>,
) -> AuthoritativeRun<'_> {
    AuthoritativeRun {
        provider: AuthoritativeProviderSource::Shared(provider),
        lib_metadata,
        file_metadata,
        library_prefix: LibraryPrefixCompletion::Complete,
        diagnostic_schedule: DiagnosticSchedule::OnDemand,
        incremental_facts: false,
        leak_at_end: false,
        tracing: None,
        bind_span: Mutex::new(None),
    }
}

/// Add the documents of `sources` to `store`, in order: the sources no
/// Program holds a document for are bound and recorded in `documents`, the
/// others (`shared` says which) are those documents.
fn publish_sources(
    store: &mut EphemeralDocumentStore,
    mut sources: Vec<crate::ProgramSource>,
    shared: &[SharedDocument],
    workers: WorkerBudget,
    documents: Option<&DocumentRegistry>,
) {
    let mut bind_data =
        bind_sources_in_program_order(&mut sources, store.identity_domain(), workers, None)
            .into_iter();
    for (index, source) in sources.into_iter().enumerate() {
        let builder = match source {
            crate::ProgramSource::New(builder) => builder,
            crate::ProgramSource::Shared(document) => {
                store
                    .adopt(document)
                    .expect("a shared document must belong to the Program's identity domain");
                continue;
            }
        };
        let document = store
            .publish_builder(
                builder,
                bind_data.next().expect("a bind of every new source"),
            )
            .expect("completed bind must belong to the ephemeral document domain");
        if let (Some(documents), Some(SharedDocument::New(address))) =
            (documents, shared.get(index))
        {
            documents.insert(DocumentAddress::clone(address), &document);
        }
    }
}

/// A checker over the Program (globals merged, no source checked).
fn new_checker_state(owner: &LiveOwner) -> CheckerState<'_> {
    let mut state = init_checker_state(
        &owner.snapshot,
        &owner.options,
        Some((&*owner.provider, &*owner.metadata)),
        owner.host.clone(),
        None,
        Some(0),
        false,
        1,
    );
    // A query reads the types of a few files, so its tables grow from their
    // least size. Room for a check of the whole program was most of what the
    // checkers of parallel requests held, and took longer to get than to grow.
    reserve_type_tables(&mut state, 0);
    state
}

#[cfg(test)]
#[path = "../tests/unit/live/tests.rs"]
mod tests;
