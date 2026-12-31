//! The files of a package's extraction (tsgo `aliasresolver.go` and
//! `autoImportRegistryCloneHost.GetSourceFile`): what each is parsed as, and
//! that the checkers a chain of re-exports takes read each of them once.

use tsc_host::MemoryCompilerHost;

use super::*;

const PACKAGE: [(&str, &str); 5] = [
    (
        "/repo/lib/index.ts",
        "export * from \"./a.js\";\nimport \"./script\";\nimport \"missing\";\n",
    ),
    ("/repo/lib/b.tsx", "export const deep = 1;\n"),
    ("/repo/lib/script.ts", "declare const everywhere: number;\n"),
    ("/repo/lib/unused.ts", "export const unused = 1;\n"),
    // Read outside the program: only a re-export leads to it.
    ("/repo/lib/a.js", "export * from \"./b\";\n"),
];

fn host() -> MemoryCompilerHost {
    host_of(&PACKAGE)
}

fn host_of(files: &[(&str, &str)]) -> MemoryCompilerHost {
    files
        .iter()
        .fold(
            MemoryCompilerHost::builder("/repo"),
            |builder, (name, text)| builder.file(*name, text.as_bytes().to_vec()),
        )
        .build()
        .expect("a host")
}

fn path_of(file_name: &str) -> String {
    file_name.to_owned()
}

fn names<'a>(files: &'a AliasFiles<'_>) -> Vec<&'a str> {
    files
        .files
        .iter()
        .map(|file| file.file_name.as_str())
        .collect()
}

#[test]
fn a_file_is_read_and_resolved_once_for_all_the_checkers() {
    let host = host();
    let options = alias_options();
    let mut resolver = ModuleResolver::new(&host, &options).expect("a resolver");
    let mut files = AliasFiles::new(&host, None, WorkerBudget::serial(), &path_of, None);
    let index = "/repo/lib/index.ts".to_owned();
    files.read(&mut resolver, std::slice::from_ref(&index));
    let first = Arc::clone(&files.files[0]);
    files.read(
        &mut resolver,
        &[
            index,
            "/repo/lib/gone.ts".to_owned(),
            "/repo/lib/a.js".to_owned(),
        ],
    );
    assert_eq!(names(&files), ["/repo/lib/index.ts", "/repo/lib/a.js"]);
    assert!(Arc::ptr_eq(&first, &files.files[0]));
    assert_eq!(files.indices.get("/repo/lib/gone.ts"), Some(&None));
}

#[test]
fn the_workers_read_a_package_as_one_thread_does() {
    let host = host();
    let options = alias_options();
    let mut wanted = PACKAGE.map(|(name, _)| name.to_owned()).to_vec();
    wanted.insert(2, "/repo/lib/gone.ts".to_owned());
    let read = |workers: WorkerBudget| {
        let mut resolver = ModuleResolver::new(&host, &options).expect("a resolver");
        let mut files = AliasFiles::new(&host, None, workers, &path_of, None);
        files.read(&mut resolver, &wanted);
        let requests: Vec<_> = files
            .files
            .iter()
            .map(|file| {
                let mut answers: Vec<_> = file
                    .requests
                    .iter()
                    .map(|(specifier, answer)| match answer {
                        ModuleAnswer::Source { file_name, .. } => {
                            (specifier.clone(), Some(file_name.clone()))
                        }
                        ModuleAnswer::Other(_) => (specifier.clone(), None),
                    })
                    .collect();
                answers.sort();
                (file.file_name.clone(), answers)
            })
            .collect();
        let mut indices: Vec<_> = files.indices.iter().map(|(k, v)| (k.clone(), *v)).collect();
        indices.sort();
        (requests, indices)
    };
    let alone = read(WorkerBudget::serial());
    assert_eq!(alone.0.len(), PACKAGE.len());
    let four = std::num::NonZeroUsize::new(4).expect("four");
    assert_eq!(read(WorkerBudget::new(four)), alone);
}

#[test]
fn the_checkers_take_the_parse_the_requests_were_found_in() {
    let host = host();
    let documents = DocumentRegistry::new();
    let options = alias_options();
    let mut resolver = ModuleResolver::new(&host, &options).expect("a resolver");
    let mut files = AliasFiles::new(
        &host,
        Some(&documents),
        WorkerBudget::serial(),
        &path_of,
        None,
    );
    files.read(&mut resolver, &PACKAGE.map(|(name, _)| name.to_owned()));
    assert!(files.files.iter().all(|file| file.syntax.is_available()));
    let alias = AliasResolver::new(&files, files.files.len() - 1, true).expect("a checker");
    assert!(files.files.iter().all(|file| !file.syntax.is_available()));
    // Its documents are found under the options the requests are planned with,
    // whatever the file's extension.
    let mut again = AliasFiles::new(
        &host,
        Some(&documents),
        WorkerBudget::serial(),
        &path_of,
        None,
    );
    again.read(&mut resolver, &PACKAGE.map(|(name, _)| name.to_owned()));
    assert!(again.files.iter().all(|file| !file.syntax.is_available()));
    drop(alias);
}

#[test]
fn a_kept_file_is_taken_while_its_text_stands() {
    let wanted = PACKAGE.map(|(name, _)| name.to_owned());
    let options = alias_options();
    let read = |host: &MemoryCompilerHost, kept: Option<&KeptFiles>| {
        let mut resolver = ModuleResolver::new(host, &options).expect("a resolver");
        let mut files = AliasFiles::new(host, None, WorkerBudget::serial(), &path_of, kept);
        files.read(&mut resolver, &wanted);
        files.files
    };
    let kept = KeptFiles {
        by_path: read(&host(), None)
            .into_iter()
            .map(|file| (file.path.clone(), file))
            .collect(),
        outside_program: Vec::new(),
    };
    let mut edited = PACKAGE;
    edited[0].1 = "export * from \"./b\";\n";
    for file in read(&host_of(&edited), Some(&kept)) {
        let same = Arc::ptr_eq(&file, &kept.by_path[&file.path]);
        assert_eq!(same, file.path != "/repo/lib/index.ts", "{}", file.path);
        assert_eq!(
            file.requests.contains_key("./b"),
            !same || file.path == "/repo/lib/a.js"
        );
    }
}

#[test]
fn only_syntax_makes_a_file_a_module() {
    let host = host();
    let options = alias_options();
    let mut resolver = ModuleResolver::new(&host, &options).expect("a resolver");
    let (mut alias, modules) = extract_from_resolved_files(
        AliasFiles::new(&host, None, WorkerBudget::serial(), &path_of, None),
        &mut resolver,
        &[
            "/repo/lib/index.ts".to_owned(),
            "/repo/lib/script.ts".to_owned(),
        ],
        &[],
        true,
        |alias, _| {
            alias
                .with_checker(|checker| {
                    (0..2)
                        .map(|file| {
                            checker
                                .binder
                                .source(file)
                                .external_module_indicator
                                .is_some()
                        })
                        .collect::<Vec<_>>()
                })
                .expect("a program with files")
        },
    )
    .expect("a program");
    assert_eq!(modules, [true, false]);
    assert!(alias.with_checker(|_| ()).is_some());
}

#[test]
fn a_package_extracted_again_starts_with_the_files_its_last_extraction_ended_with() {
    let index = "/repo/lib/index.ts".to_owned();
    // The names each checker finds in the module, and what is kept.
    let extract = |host: &MemoryCompilerHost, kept: Option<&KeptFiles>| {
        let options = alias_options();
        let mut resolver = ModuleResolver::new(host, &options).expect("a resolver");
        let mut answers = Vec::new();
        let (alias, ()) = extract_from_resolved_files(
            AliasFiles::new(host, None, WorkerBudget::serial(), &path_of, kept),
            &mut resolver,
            std::slice::from_ref(&index),
            &[],
            true,
            |alias, _| {
                let names = alias.with_checker(|checker| {
                    let root = checker.binder.source(0).root;
                    let module = checker.binder.node_symbol(root).expect("a module");
                    let exports = checker
                        .get_exports_of_module_symbols(module)
                        .expect("the module's exports");
                    let mut names: Vec<_> = exports
                        .iter()
                        .map(|&symbol| {
                            let symbol = checker.binder.symbol(symbol);
                            let name = symbol.escaped_name.unescape();
                            name.to_string_lossy().into_owned()
                        })
                        .collect();
                    names.sort();
                    names
                });
                answers.push(names.expect("a program with files"));
            },
        )
        .expect("a program");
        (answers, alias.kept_files())
    };
    let deep = vec!["deep".to_owned()];
    // The re-exports lead to one file after the other.
    let (answers, kept) = extract(&host(), None);
    assert_eq!(answers, [vec![], vec![], deep.clone()]);
    assert_eq!(kept.outside_program, ["/repo/lib/a.js", "/repo/lib/b.tsx"]);
    // Again: one checker has them all.
    let mut edited = PACKAGE;
    edited[0].1 = "export * from \"./a.js\";\n";
    let (answers, kept) = extract(&host_of(&edited), Some(&kept));
    assert_eq!(answers, [deep]);
    assert_eq!(kept.outside_program, ["/repo/lib/a.js", "/repo/lib/b.tsx"]);
    // A file no module resolves to any more is read once more, and not kept.
    edited[0].1 = "export * from \"./unused\";\n";
    let (answers, kept) = extract(&host_of(&edited), Some(&kept));
    assert_eq!(answers, [vec![], vec!["unused".to_owned()]]);
    assert_eq!(kept.outside_program, ["/repo/lib/unused.ts"]);
    assert_eq!(kept.by_path.len(), 2);
}
