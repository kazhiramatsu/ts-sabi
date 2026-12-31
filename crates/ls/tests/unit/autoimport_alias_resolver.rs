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
    PACKAGE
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
    let mut files = AliasFiles::new(&host, None, WorkerBudget::serial(), &path_of);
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
fn the_checkers_take_the_parse_the_requests_were_found_in() {
    let host = host();
    let documents = DocumentRegistry::new();
    let options = alias_options();
    let mut resolver = ModuleResolver::new(&host, &options).expect("a resolver");
    let mut files = AliasFiles::new(&host, Some(&documents), WorkerBudget::serial(), &path_of);
    files.read(&mut resolver, &PACKAGE.map(|(name, _)| name.to_owned()));
    assert!(files.files.iter().all(|file| file.syntax.is_available()));
    let alias = AliasResolver::new(&files, files.files.len() - 1, true).expect("a checker");
    assert!(files.files.iter().all(|file| !file.syntax.is_available()));
    // Its documents are found under the options the requests are planned with,
    // whatever the file's extension.
    let mut again = AliasFiles::new(&host, Some(&documents), WorkerBudget::serial(), &path_of);
    again.read(&mut resolver, &PACKAGE.map(|(name, _)| name.to_owned()));
    assert!(again.files.iter().all(|file| !file.syntax.is_available()));
    drop(alias);
}

#[test]
fn only_syntax_makes_a_file_a_module() {
    let host = host();
    let options = alias_options();
    let mut resolver = ModuleResolver::new(&host, &options).expect("a resolver");
    let (mut alias, modules) = extract_from_resolved_files(
        AliasFiles::new(&host, None, WorkerBudget::serial(), &path_of),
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
