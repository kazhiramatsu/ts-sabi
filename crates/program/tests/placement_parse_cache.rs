//! A load whose Program shares parses with others (an editor's): a source no
//! Program holds yet is parsed at its final identities in the domain they
//! share, so the checker relocates no tree; one that is held is taken from
//! the cache and parsed nowhere.
use std::{
    num::NonZeroUsize,
    path::PathBuf,
    sync::{Arc, Mutex, MutexGuard, PoisonError},
};
use tsc_diagnostics::TextSnapshot;
use tsc_host::MemoryCompilerHost;
use tsc_program::{
    load_no_lib_program, CachedParse, CompilerOptions, ParseCache, ParseCacheHandle,
    PreparedProgram, ProgramLoadLimits, ProgramOptions, WorkerBudget,
};
use tsc_syntax::{ParseOptions, SourceFile};
use tsc_types::{IdentityDomain, IdentitySpace, JsStr};

/// The tests count the process's identities, so one runs at a time.
fn identities() -> MutexGuard<'static, ()> {
    static IDENTITIES: Mutex<()> = Mutex::new(());
    IDENTITIES.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The parses of an earlier Program.
#[derive(Default)]
struct Held(Vec<Arc<SourceFile>>);

impl ParseCache for Held {
    fn find(
        &self,
        file_name: JsStr<'_>,
        snapshot: &TextSnapshot,
        _: &ParseOptions,
    ) -> Option<CachedParse> {
        let held = self.0.iter().find(|source| {
            source.file_name.as_js() == file_name && source.text() == snapshot.text()
        })?;
        Some(CachedParse::new(Arc::clone(held), Arc::new(())))
    }
}

fn load(domain: &IdentityDomain, held: Held, main: &str) -> PreparedProgram {
    let options = ProgramOptions::default().with_parse_cache(ParseCacheHandle::new(Arc::new(held)));
    load_with(domain, options, main)
}

fn load_with(domain: &IdentityDomain, options: ProgramOptions, main: &str) -> PreparedProgram {
    let host = MemoryCompilerHost::builder("/p")
        .file("/p/main.ts", main.as_bytes().to_vec())
        .file("/p/a.ts", b"import './b'; export const a = 1;".to_vec())
        .file("/p/b.ts", b"export const b = 'text';".to_vec())
        .build()
        .unwrap();
    load_no_lib_program(
        &host,
        &[PathBuf::from("/p/main.ts")],
        CompilerOptions {
            no_emit: Some(true),
            ..Default::default()
        },
        options
            .with_no_lib(true)
            .with_types(Vec::new())
            .with_identity_domain(domain.clone()),
        ProgramLoadLimits::new(100, 100, 100, 1 << 20, 1 << 20)
            .with_workers(WorkerBudget::new(NonZeroUsize::new(4).unwrap())),
    )
    .unwrap()
}

/// The trees the load parsed itself, by file name.
fn parsed(program: &PreparedProgram) -> Vec<SourceFile> {
    program
        .source_files()
        .iter()
        .filter_map(|source| source.preparsed_syntax().take())
        .map(|parsed| parsed.into_parts().1)
        .collect()
}

#[test]
fn a_load_that_shares_parses_places_its_own_and_takes_the_held_ones() {
    let _identities = identities();
    let domain = IdentityDomain::new();
    let program = load(
        &domain,
        Held::default(),
        "import './a'; export const x = 0;",
    );
    assert_eq!(program.source_files().len(), 3);
    let first = parsed(&program);
    assert_eq!(first.len(), 3);
    for source in &first {
        assert!(source.arena.is_published(), "{:?}", source.file_name);
        let leases = source.arena.identity_leases().expect("leased identities");
        assert!(leases.nodes.belongs_to(&domain));
        assert_eq!(
            source.lease_identities(&domain).unwrap().nodes,
            leases.nodes
        );
    }

    // The next Program reads an edited main file; the others are held.
    let held = Held(first.into_iter().map(Arc::new).collect());
    let nodes = |domain: &IdentityDomain| {
        let stats = domain.stats().unwrap();
        stats.space(IdentitySpace::Node).active_values
    };
    let before = nodes(&domain);
    let program = load(&domain, held, "import './a'; export const y = 0;");
    assert_eq!(program.source_files().len(), 3);
    let second = parsed(&program);
    assert_eq!(second.len(), 1);
    assert_eq!(second[0].file_name, "/p/main.ts");
    assert!(second[0].arena.is_published());
    // The rooms' unused ends went back.
    let nodes_of_main = second[0].arena.nodes().len() as u64;
    assert!(nodes(&domain) <= before + nodes_of_main);
}

#[test]
fn an_edited_source_takes_the_place_its_earlier_versions_left() {
    let _identities = identities();
    let domain = IdentityDomain::new();
    let node_end = || {
        let stats = domain.stats().unwrap();
        stats.space(IdentitySpace::Node).bump
    };
    let program = load(&domain, Held::default(), "import './a';");
    let mut held: Vec<_> = parsed(&program).into_iter().map(Arc::new).collect();
    drop(program);
    held.retain(|source| source.file_name != "/p/main.ts");
    let start = node_end();
    // An editor builds the next Program while it still has the last one.
    let mut last = None;
    let mut nodes = 0;
    for edit in 0..80 {
        let main = format!("import './a'; export const x{edit} = {edit} + {edit} * {edit};");
        let program = load(&domain, Held(held.clone()), &main);
        let edited = parsed(&program).pop().expect("the edited source is parsed");
        nodes = edited.arena.nodes().len() as u32;
        last = Some((program, edited));
    }
    drop(last);
    assert!(
        node_end() < start + 40 * nodes,
        "80 versions of {nodes} nodes each: {start} -> {}",
        node_end()
    );
}

/// The binds of a load that parsed enough run beside the loader's walk: the
/// identities are reserved when the read-ahead has ended, and what the crew
/// has bound at the hand-off travels with its tree. A bind the read-ahead's
/// workers made while they waited does so in any load.
#[test]
fn a_load_that_shares_parses_binds_what_it_parsed() {
    let _identities = identities();
    let small = "import './a'; export const x = 0;".to_owned();
    // Lines as long as ordinary ones: a denser text does not fit the room its
    // length gives it, and its bind is left to the checker.
    let large = (0..8_000).fold(small.clone(), |mut text, index| {
        text.push_str(&format!(
            "export const x{index} = 'the text of x{index}';\n"
        ));
        text
    });
    for main in [&small, &large] {
        let domain = IdentityDomain::new();
        let options = ProgramOptions::default()
            .with_parse_cache(ParseCacheHandle::new(Arc::new(Held::default())))
            .with_source_binding();
        let program = load_with(&domain, options, main);
        program.finish_source_binding();
        let mut sources = 0;
        for source in program.source_files() {
            let parsed = source.preparsed_syntax().take().expect("a parsed source");
            let (reservation, data, _tree) = parsed.into_bind_parts();
            // What no worker has bound of a small rest is the checker's.
            let reserved = data.is_some() || source.text().len() == large.len();
            assert!(reservation.is_some() || !reserved, "{:?}", source.path());
            assert!(reserved || main == &large || reservation.is_none());
            if let Some(data) = data {
                assert!(data.identity_owned_by(&domain));
            }
            sources += 1;
        }
        assert_eq!(sources, 3);
    }
}
