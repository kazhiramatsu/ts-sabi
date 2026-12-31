//! The checkers of a Program kept alive (tsgo's project checker pool).

use super::*;
use crate::{
    AuthoritativeModuleLookupFailure, AuthoritativeModuleRequest, AuthoritativeModuleResolution,
    AuthoritativeSourceToken,
};

struct NoModules;

impl AuthoritativeModuleProvider for NoModules {
    fn resolve_module(
        &self,
        _request: AuthoritativeModuleRequest<'_>,
    ) -> Result<AuthoritativeModuleResolution, AuthoritativeModuleLookupFailure> {
        unreachable!("the Program has no module requests")
    }
}

/// A Program of one file.
fn program(text: &str) -> LiveChecker {
    let file = InputFile::new("/main.ts", text);
    let metadata = AuthoritativeSourceMetadata {
        token: AuthoritativeSourceToken(0),
        file_name: file.name.clone(),
        may_be_emitted: true,
        implied_node_format: None,
        implied_node_format_for_emit: None,
        project_reference: None,
    };
    LiveChecker::new(
        LiveCheckerInputs {
            libs: Vec::new(),
            files: vec![file],
            lib_metadata: Vec::new(),
            file_metadata: vec![metadata],
            options: CompilerOptions::default(),
            current_directory: "/".into(),
            files_outside_program: 0,
        },
        Box::new(NoModules),
        WorkerBudget::serial(),
        None,
    )
    .expect("a Program without module requests")
}

fn has_diagnostics_checker(checker: &LiveChecker) -> bool {
    let Live::Checked(cell) = &checker.live else {
        panic!("the Program has a file");
    };
    cell.with_dependent(|_, live| lock(&live.diagnostics).is_some())
}

#[test]
fn the_first_diagnostics_create_their_checker() {
    let checker = program("const text: string = 1;\n");
    // Neither the files nor another checker wait for it.
    assert_eq!(checker.with_files(|binder| binder.file_count()), Some(1));
    assert_eq!(
        checker.with_query_checker(|state| state.binder.file_count()),
        Some(1)
    );
    assert!(checker.global_diagnostics_so_far().is_empty());
    assert!(!has_diagnostics_checker(&checker));

    let codes: Vec<_> = checker
        .semantic_diagnostics(0)
        .expect("a check without module requests")
        .iter()
        .map(|diagnostic| diagnostic.code())
        .collect();
    assert_eq!(codes, [2322]);
    assert!(has_diagnostics_checker(&checker));
}

/// The query checkers made, and how many of them are idle.
fn query_checkers(checker: &LiveChecker) -> (usize, usize) {
    let Live::Checked(cell) = &checker.live else {
        panic!("the Program has a file");
    };
    cell.with_dependent(|_, live| {
        let pool = lock(&live.query.pool);
        (pool.made, pool.idle.len())
    })
}

#[test]
fn a_request_beside_another_takes_a_query_checker_of_its_own() {
    let checker = program("export const value = 1;\n");
    checker.with_query_checker(|_| {
        assert_eq!(query_checkers(&checker), (1, 0));
        std::thread::scope(|scope| {
            scope.spawn(|| checker.with_query_checker(|_| ()));
        });
        assert_eq!(query_checkers(&checker), (2, 1));
    });
    // One after the other they take the same.
    checker.with_query_checker(|_| ());
    checker.with_query_checker(|_| ());
    assert_eq!(query_checkers(&checker), (2, 2));
}

#[test]
fn a_request_that_panics_gives_its_query_checker_back() {
    let checker = program("export const value = 1;\n");
    let request = std::panic::AssertUnwindSafe(|| {
        checker.with_query_checker::<()>(|_| panic!("a request's panic"))
    });
    assert!(std::panic::catch_unwind(request).is_err());
    assert_eq!(query_checkers(&checker), (1, 1));
}
