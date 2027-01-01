//! tsgo `ls/autoimport/aliasresolver.go`: the checker the registry
//! extracts a package's exports with. Its program's source files are the
//! package's entrypoints; a module the checker resolves from them is read
//! outside the program, so its declarations join no global scope. A
//! non-relative module the checker cannot resolve is recorded: it may be an
//! ambient module another package declares (the registry's second pass).
//!
//! tsgo reads a module's file when the checker first resolves it, a
//! JavaScript one included (`GetSourceFileForResolvedModule` parses any
//! file, and an alias resolution reports no resolution diagnostic); ts-sabi's
//! checker takes its files up front, so it is built again with the files it
//! resolved modules to until it resolved none it lacked. [`AliasFiles`] keeps
//! the files between these checkers: each is read, parsed and its modules
//! resolved once. The next extraction of a package starts with the files its
//! last one ended with ([`KeptFiles`]).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use rustc_hash::FxHashMap;
use tsc_checker::live::{LiveChecker, LiveCheckerInputs};
use tsc_checker::state::CheckerState;
use tsc_checker::{
    AuthoritativeModuleLookupFailure, AuthoritativeModuleProvider, AuthoritativeModuleRequest,
    AuthoritativeModuleResolution, AuthoritativeNotFoundModule, AuthoritativePackageId,
    AuthoritativeResolutionMode, AuthoritativeResolvedModule, AuthoritativeSourceMetadata,
    AuthoritativeSourceToken, AuthoritativeUntypedModule, CompilerOptions, InputFile,
};
use tsc_compiler::{BoundDocument, DocumentRegistry};
use tsc_diagnostics::{DocumentVersion, TextSnapshot};
use tsc_host::CompilerHost;
use tsc_program::{
    HostResolvedModule, ModuleExtension, ModuleResolver, ParseCache, PreparedSourceFile,
    PreparsedSyntax, ProgramPath, ResolutionMode, ResolutionOutcome, WorkerBudget,
};
use tsc_types::{JsStr, JsString};

/// tsgo `onFailedAmbientModuleLookup`'s records.
#[derive(Debug, Default)]
pub(super) struct FailedLookups {
    /// The module names (tsgo `failedAmbientModuleLookupTargets`).
    pub(super) targets: BTreeSet<String>,
    /// The files that asked, by path, with their names (tsgo
    /// `failedAmbientModuleLookupSources`).
    pub(super) sources: BTreeMap<String, String>,
}

/// tsgo `aliasResolver` with its checker.
pub(super) struct AliasResolver {
    pub(super) checker: LiveChecker,
    /// The checker's files, the program's files first: name and path.
    pub(super) files: Vec<(String, String)>,
    sources: Vec<Arc<AliasFile>>,
    /// How many of `files` are the program's.
    pub(super) program_file_count: usize,
    pub(super) failed: Arc<Mutex<FailedLookups>>,
    wanted: Arc<Mutex<WantedFiles>>,
    /// Which of `files` the checker resolved a module to.
    resolved_to: Arc<[AtomicBool]>,
}

/// tsgo's alias resolver reads a module's file when its checker resolves
/// the module (`GetSourceFileForResolvedModule`). This checker has its files
/// up front: `extract` runs over a checker of the files read so far and, while
/// it resolved modules to files it had not read, again over a checker with
/// those files too. The last answer is returned with its checker. A checker is
/// kept until the next is built, so the next takes the documents both read.
/// The first checker has the files the package's last extraction resolved
/// modules to, in that extraction's order: outside the program, a file no
/// module resolves to any more changes nothing.
///
/// The checker's program is `program_files`, with `other_files` read outside
/// it (the second pass's files that failed a lookup); a file that cannot be
/// read is left out. `resolver` resolves the checker's modules (tsgo's
/// `GetResolvedModule`, ESM mode); failed lookups are recorded unless
/// `record_failures` is off.
pub(super) fn extract_from_resolved_files<'r, T>(
    mut files: AliasFiles<'_>,
    resolver: &mut ModuleResolver<'r>,
    program_files: &[String],
    other_files: &[String],
    record_failures: bool,
    mut extract: impl FnMut(&mut AliasResolver, &mut ModuleResolver<'r>) -> T,
) -> Option<(AliasResolver, T)> {
    files.read(resolver, program_files);
    let program_file_count = files.files.len();
    if program_file_count == 0 && other_files.is_empty() {
        return None;
    }
    files.read(resolver, other_files);
    if let Some(kept) = files.kept {
        files.read(resolver, &kept.outside_program);
    }
    let mut previous: Option<AliasResolver> = None;
    loop {
        let mut alias = AliasResolver::new(&files, program_file_count, record_failures)?;
        drop(previous.take());
        let extracted = extract(&mut alias, resolver);
        let wanted = alias.wanted_files();
        if wanted.is_empty() {
            return Some((alias, extracted));
        }
        files.read(resolver, &wanted);
        previous = Some(alias);
    }
}

/// The files an alias resolver's checkers read.
pub(super) struct AliasFiles<'a> {
    host: &'a (dyn CompilerHost + Sync),
    documents: Option<&'a DocumentRegistry>,
    workers: WorkerBudget,
    path_of: &'a (dyn Fn(&str) -> String + Sync),
    /// The files of the package's last extraction, if their module requests'
    /// answers stand.
    kept: Option<&'a KeptFiles>,
    files: Vec<Arc<AliasFile>>,
    /// Where `files` has each file asked for so far, by path: nowhere when
    /// it cannot be read.
    indices: Arc<FxHashMap<String, Option<usize>>>,
}

/// The files an extraction's last checker used.
#[derive(Debug, Default)]
pub(super) struct KeptFiles {
    by_path: FxHashMap<String, Arc<AliasFile>>,
    /// The names of those it resolved a module to outside the program, in its
    /// order.
    outside_program: Vec<String>,
}

/// One file the checker reads.
#[derive(Debug)]
pub(super) struct AliasFile {
    file_name: String,
    path: String,
    snapshot: Arc<TextSnapshot>,
    /// The parse the requests were found in, for the first checker; the next
    /// ones find that checker's document in the registry.
    syntax: PreparsedSyntax,
    /// The module requests' answers, by specifier.
    requests: FxHashMap<String, ModuleAnswer>,
}

/// What a module request resolves to.
#[derive(Debug)]
enum ModuleAnswer {
    /// A file the checker reads when it asks for the module.
    Source {
        module: Box<HostResolvedModule>,
        file_name: String,
        path: String,
    },
    Other(AuthoritativeModuleResolution),
}

impl<'a> AliasFiles<'a> {
    pub(super) fn new(
        host: &'a (dyn CompilerHost + Sync),
        documents: Option<&'a DocumentRegistry>,
        workers: WorkerBudget,
        path_of: &'a (dyn Fn(&str) -> String + Sync),
        kept: Option<&'a KeptFiles>,
    ) -> Self {
        Self {
            host,
            documents,
            workers,
            path_of,
            kept,
            files: Vec::new(),
            indices: Arc::default(),
        }
    }

    /// Read the files not read before, and resolve their module requests: on
    /// the workers, each with a module resolver of its own, or here with
    /// `resolver` when there is one worker or one file.
    fn read(&mut self, resolver: &mut ModuleResolver<'_>, file_names: &[String]) {
        let indices = Arc::make_mut(&mut self.indices);
        let mut wanted = Vec::new();
        for file_name in file_names {
            let path = (self.path_of)(file_name);
            if !indices.contains_key(&path) {
                indices.insert(path.clone(), None);
                wanted.push((file_name.clone(), path));
            }
        }
        let options = alias_options();
        let read: Vec<Arc<AliasFile>> = if self.workers.max_workers() < 2 || wanted.len() < 2 {
            wanted
                .into_iter()
                .filter_map(|(file_name, path)| self.read_file(resolver, &options, file_name, path))
                .collect()
        } else {
            let resolver_options = CompilerOptions::default();
            let mut read: Vec<(usize, Arc<AliasFile>)> = self
                .workers
                .map_spawning(
                    wanted.into_iter().enumerate().collect(),
                    || {
                        ModuleResolver::new(self.host, &resolver_options)
                            .expect("the caller made a resolver over this host")
                    },
                    |resolver, (ordinal, (file_name, path)), _| {
                        let file = self.read_file(resolver, &options, file_name, path)?;
                        Some((ordinal, file))
                    },
                    |_| (),
                )
                .into_iter()
                .flat_map(|((), files)| files)
                .collect();
            read.sort_unstable_by_key(|&(ordinal, _)| ordinal);
            read.into_iter().map(|(_, file)| file).collect()
        };
        let indices = Arc::make_mut(&mut self.indices);
        for file in read {
            indices.insert(file.path.clone(), Some(self.files.len()));
            self.files.push(file);
        }
    }

    /// One file with its parse and its module requests' answers, those of the
    /// last extraction when its text did not change; none when it cannot be
    /// read.
    fn read_file(
        &self,
        resolver: &mut ModuleResolver<'_>,
        options: &CompilerOptions,
        file_name: String,
        path: String,
    ) -> Option<Arc<AliasFile>> {
        let bytes = self
            .host
            .read_file_js(JsStr::from_str(&file_name))
            .ok()
            .flatten()?;
        let text = tsc_program::decode_host_text(bytes).ok()?;
        let snapshot = TextSnapshot::new(text, DocumentVersion::default());
        if let Some(kept) = self.kept.and_then(|kept| kept.by_path.get(&path)) {
            if kept.file_name == file_name && kept.snapshot.has_text_of(&snapshot) {
                return Some(Arc::clone(kept));
            }
        }
        let cache = self.documents.map(|documents| documents as &dyn ParseCache);
        let (specifiers, syntax) = module_requests(&file_name, &path, &snapshot, options, cache);
        let requests = specifiers
            .into_iter()
            .map(|specifier| {
                let answer = self.answer(resolver, &file_name, &specifier);
                (specifier, answer)
            })
            .collect();
        Some(Arc::new(AliasFile {
            file_name,
            path,
            snapshot,
            syntax,
            requests,
        }))
    }

    /// tsgo `aliasResolver.GetResolvedModule`'s resolution.
    fn answer(
        &self,
        resolver: &mut ModuleResolver<'_>,
        containing_file: &str,
        specifier: &str,
    ) -> ModuleAnswer {
        let outcome = resolver.resolve(
            JsStr::from_str(containing_file),
            JsStr::from_str(specifier),
            ResolutionMode::EsNext,
        );
        match outcome {
            Ok(ResolutionOutcome::Resolved(module)) if is_source(module.extension()) => {
                let file_name = module
                    .resolved_file()
                    .display()
                    .to_string_lossy()
                    .into_owned();
                let path = (self.path_of)(&file_name);
                ModuleAnswer::Source {
                    module: Box::new(module),
                    file_name,
                    path,
                }
            }
            Ok(ResolutionOutcome::Resolved(module)) => ModuleAnswer::Other(untyped(&module)),
            _ => ModuleAnswer::Other(not_found()),
        }
    }
}

/// The specifiers a file's checker may ask for, each once, with the parse
/// they were found in.
fn module_requests(
    file_name: &str,
    path: &str,
    snapshot: &Arc<TextSnapshot>,
    options: &CompilerOptions,
    cache: Option<&dyn ParseCache>,
) -> (Vec<String>, PreparsedSyntax) {
    let planned = ProgramPath::from_js_parts(JsStr::from_str(file_name), JsStr::from_str(path))
        .ok()
        .and_then(|path| {
            let source = PreparedSourceFile::from_snapshot(path, Arc::clone(snapshot));
            tsc_program::plan_source_requests_retaining_syntax(&source, options, cache).ok()
        });
    let Some((plan, syntax)) = planned else {
        return (Vec::new(), PreparsedSyntax::empty());
    };
    let mut seen = BTreeSet::new();
    let specifiers = plan
        .module_requests()
        .iter()
        .map(|key| key.specifier().to_string_lossy().into_owned())
        .filter(|specifier| seen.insert(specifier.clone()))
        .collect();
    (specifiers, syntax)
}

/// tsgo `aliasResolver.Options`. Its files are parsed without the options
/// that make a file a module (`autoImportRegistryCloneHost.GetSourceFile`
/// passes no `ExternalModuleIndicatorOptions`): only its syntax does.
fn alias_options() -> CompilerOptions {
    CompilerOptions {
        no_check: Some(true),
        module_detection: Some(MODULE_DETECTION_LEGACY),
        ..CompilerOptions::default()
    }
}

/// tsc `ModuleDetectionKind.Legacy`.
const MODULE_DETECTION_LEGACY: i32 = 1;

impl AliasResolver {
    /// tsgo `newAliasResolver` with `checker.NewChecker`: a checker of the
    /// files read so far, whose program is the first `program_file_count`.
    fn new(
        files: &AliasFiles<'_>,
        program_file_count: usize,
        record_failures: bool,
    ) -> Option<Self> {
        let failed = Arc::new(Mutex::new(FailedLookups::default()));
        let wanted = Arc::new(Mutex::new(WantedFiles::default()));
        let resolved_to: Arc<[AtomicBool]> =
            files.files.iter().map(|_| AtomicBool::new(false)).collect();
        let provider = AliasModuleProvider {
            files: files.files.clone(),
            indices: Arc::clone(&files.indices),
            failed: record_failures.then(|| Arc::clone(&failed)),
            wanted: Arc::clone(&wanted),
            resolved_to: Arc::clone(&resolved_to),
        };
        let file_metadata = files
            .files
            .iter()
            .enumerate()
            .map(|(index, file)| AuthoritativeSourceMetadata {
                token: AuthoritativeSourceToken(index as u32),
                file_name: JsString::from(file.file_name.as_str()),
                may_be_emitted: false,
                // tsgo `aliasResolver`'s format hooks (`GetImpliedNodeFormatForEmit`,
                // `GetEmitSyntaxForUsageLocation`, `GetDefaultResolutionModeForFile`,
                // ...) answer ESNext for every file: a `.d.cts` file's
                // `export { default as x } from "./x.cjs"` of an `export =`
                // module has no synthetic default there.
                implied_node_format: Some(AuthoritativeResolutionMode::EsNext),
                implied_node_format_for_emit: Some(AuthoritativeResolutionMode::EsNext),
                project_reference: None,
            })
            .collect();
        let inputs = LiveCheckerInputs {
            libs: Vec::new(),
            files: files
                .files
                .iter()
                .map(|file| {
                    InputFile::from_snapshot(file.file_name.as_str(), Arc::clone(&file.snapshot))
                        .with_preparsed_syntax(file.syntax.clone())
                })
                .collect(),
            lib_metadata: Vec::new(),
            file_metadata,
            options: alias_options(),
            current_directory: files
                .host
                .current_directory_js()
                .unwrap_or_else(|_| JsString::from("/")),
            files_outside_program: files.files.len() - program_file_count,
        };
        // tsgo's alias resolver takes its files from the session's parse
        // cache, as the programs do.
        let checker =
            LiveChecker::new(inputs, Box::new(provider), files.workers, files.documents).ok()?;
        Some(Self {
            checker,
            files: files
                .files
                .iter()
                .map(|file| (file.file_name.clone(), file.path.clone()))
                .collect(),
            sources: files.files.clone(),
            program_file_count,
            failed,
            wanted,
            resolved_to,
        })
    }

    /// Whether the checker used its file at `index`: one of its program, or
    /// one it resolved a module to.
    fn is_used(&self, index: usize) -> bool {
        index < self.program_file_count || self.resolved_to[index].load(Ordering::Relaxed)
    }

    /// The files the checker used, for the package's next extraction.
    pub(super) fn kept_files(&self) -> KeptFiles {
        let mut kept = KeptFiles::default();
        for (index, file) in self.sources.iter().enumerate() {
            if self.is_used(index) {
                if index >= self.program_file_count {
                    kept.outside_program.push(file.file_name.clone());
                }
                kept.by_path.insert(file.path.clone(), Arc::clone(file));
            }
        }
        kept
    }

    /// The files the checker resolved a module to but has not read.
    fn wanted_files(&self) -> Vec<String> {
        self.wanted
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .files
            .clone()
    }

    /// The parsed and bound documents of the files the checker used.
    pub(super) fn documents(&self) -> Vec<Arc<BoundDocument>> {
        (0..self.files.len())
            .filter(|&index| self.is_used(index))
            .filter_map(|index| self.checker.document(index).cloned())
            .collect()
    }

    /// Run `query` over the checker.
    pub(super) fn with_checker<T>(
        &mut self,
        query: impl FnOnce(&mut CheckerState<'_>) -> T,
    ) -> Option<T> {
        self.checker.with_diagnostics_checker(query)
    }

    /// The failed lookups recorded so far.
    pub(super) fn failed_lookups(&self) -> std::sync::MutexGuard<'_, FailedLookups> {
        self.failed.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

/// Whether the checker reads a resolved module's file: a TypeScript or
/// declaration file (tsgo's resolver for the empty options finds no other).
/// A file tsgo's alias resolver parses when the checker resolves to it: a
/// TypeScript or JavaScript one.
fn is_source(extension: &ModuleExtension) -> bool {
    matches!(
        extension,
        ModuleExtension::Ts
            | ModuleExtension::Tsx
            | ModuleExtension::Dts
            | ModuleExtension::Mts
            | ModuleExtension::Dmts
            | ModuleExtension::Cts
            | ModuleExtension::Dcts
            | ModuleExtension::Js
            | ModuleExtension::Jsx
            | ModuleExtension::Mjs
            | ModuleExtension::Cjs
    )
}

fn resolved(module: &HostResolvedModule, target: usize) -> AuthoritativeModuleResolution {
    AuthoritativeModuleResolution::Resolved(AuthoritativeResolvedModule {
        target_token: AuthoritativeSourceToken(target as u32),
        resolved_file_name: module.resolved_file().display().to_owned(),
        resolved_using_ts_extension: module.resolved_using_ts_extension(),
        is_custom_resolution: false,
        is_tsx: matches!(module.extension(), ModuleExtension::Tsx),
        is_arbitrary_extension: false,
        is_external_library_import: module.is_external_library_import(),
        package_id: module
            .package_id()
            .map(|package_id| AuthoritativePackageId {
                name: package_id.name().to_owned(),
                submodule_name: package_id.submodule_name().to_owned(),
                version: package_id.version().to_owned(),
                peer_dependencies: package_id.peer_dependencies().map(JsStr::to_owned),
            }),
        alternate_result: module
            .alternate_result()
            .map(|path| path.display().to_owned()),
        types_package_exists: false,
        package_bundles_types: false,
    })
}

fn untyped(module: &HostResolvedModule) -> AuthoritativeModuleResolution {
    AuthoritativeModuleResolution::Untyped(AuthoritativeUntypedModule {
        resolved_file_name: module.resolved_file().display().to_owned(),
        package_name: module
            .package_id()
            .map(|package_id| package_id.name().to_owned()),
        alternate_result: module
            .alternate_result()
            .map(|path| path.display().to_owned()),
        types_package_exists: false,
        package_bundles_types: false,
    })
}

fn not_found() -> AuthoritativeModuleResolution {
    AuthoritativeModuleResolution::NotFound(AuthoritativeNotFoundModule::default())
}

/// tsgo `aliasResolver.GetResolvedModule`: the resolutions computed for the
/// checker's files, a failed non-relative lookup recorded.
struct AliasModuleProvider {
    /// By file token.
    files: Vec<Arc<AliasFile>>,
    /// [`AliasFiles::indices`].
    indices: Arc<FxHashMap<String, Option<usize>>>,
    failed: Option<Arc<Mutex<FailedLookups>>>,
    wanted: Arc<Mutex<WantedFiles>>,
    /// [`AliasResolver::resolved_to`].
    resolved_to: Arc<[AtomicBool]>,
}

/// The files the checker resolved a module to but has not read, in the
/// order it asked.
#[derive(Default)]
struct WantedFiles {
    seen: BTreeSet<String>,
    files: Vec<String>,
}

impl AuthoritativeModuleProvider for AliasModuleProvider {
    fn resolve_module(
        &self,
        request: AuthoritativeModuleRequest<'_>,
    ) -> Result<AuthoritativeModuleResolution, AuthoritativeModuleLookupFailure> {
        let specifier = request.specifier.to_string_lossy();
        let file = self.files.get(request.source_token.0 as usize);
        let resolution = match file.and_then(|file| file.requests.get(&*specifier)) {
            Some(ModuleAnswer::Source {
                module,
                file_name,
                path,
            }) => match self.indices.get(path) {
                Some(Some(target)) => {
                    self.resolved_to[*target].store(true, Ordering::Relaxed);
                    resolved(module, *target)
                }
                Some(None) => not_found(),
                None => {
                    // Resolved: no failed lookup. The next checker reads the file.
                    let mut wanted = self.wanted.lock().unwrap_or_else(PoisonError::into_inner);
                    if wanted.seen.insert(file_name.clone()) {
                        wanted.files.push(file_name.clone());
                    }
                    return Ok(not_found());
                }
            },
            Some(ModuleAnswer::Other(resolution)) => resolution.clone(),
            None => not_found(),
        };
        if let (AuthoritativeModuleResolution::NotFound(_), Some(failed), Some(file)) =
            (&resolution, &self.failed, file)
        {
            if !tsc_program::path_is_relative(JsStr::from_str(&specifier)) {
                let mut failed = failed.lock().unwrap_or_else(PoisonError::into_inner);
                failed.targets.insert(specifier.into_owned());
                failed
                    .sources
                    .entry(file.path.clone())
                    .or_insert_with(|| file.file_name.clone());
            }
        }
        Ok(resolution)
    }

    /// tsgo `aliasResolver.GetJSXRuntimeImportSpecifier`: none.
    fn synthesizes_jsx_runtime_import(&self) -> bool {
        false
    }
}

#[cfg(test)]
#[path = "../../tests/unit/autoimport_alias_resolver.rs"]
mod tests;
