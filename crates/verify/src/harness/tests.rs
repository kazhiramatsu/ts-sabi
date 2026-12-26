use super::*;
#[test]
fn inventory_matches_parser_enum() {
    assert_eq!(
        syntax::inventory().count(),
        tsc_syntax::SyntaxKind::Count.value() as usize
    );
}

fn options(args: &[&str]) -> Result<Options> {
    Options::parse(&args.iter().map(OsString::from).collect::<Vec<_>>())
}

#[test]
fn keep_execution_and_verification_separate() {
    for args in [
        &["--node", "--types"][..],
        &["--strict"],
        &["--node", "--strict", "--strict"],
        &["--syntax", "--node"],
        &["--node", "--case", "../malicious"],
        &["--case", "../valid.ts"],
        &["--case", "valid", "--case", "valid"],
        &["--case"],
        &["--repeat", "0"],
        &["--repeat", "-2"],
        &["--repeat", "1001"],
        &["--jobs"],
        &["--jobs", "0"],
        &["--jobs", "65"],
        &["--jobs", "1", "--jobs", "2"],
        &["--baseline"],
        &["--json", "--json"],
    ] {
        assert!(options(args).and_then(|o| o.select()).is_err(), "{args:?}");
    }
    let opts = options(&[
        "--case",
        "state/errors",
        "--json",
        "--case",
        "valid",
        "--repeat",
        "2",
    ])
    .unwrap();
    assert_eq!(opts.repeat, 2);
    assert_eq!(
        opts.select()
            .unwrap()
            .iter()
            .map(|c| c.id.as_str())
            .collect::<Vec<_>>(),
        ["valid", "state/errors"]
    );
    assert!(options(&["--node"])
        .unwrap()
        .select()
        .unwrap()
        .iter()
        .all(|c| matches!(c.suite, Suite::Node(..))));
    assert!(options(&[])
        .unwrap()
        .select()
        .unwrap()
        .iter()
        .all(|c| !matches!(c.suite, Suite::Node(..))));
}

#[test]
fn catalog_requires_registered_fixtures_and_actual_claim_counts() {
    let proofs = ROOT.join("proofs");
    for name in ["syntax", "unsupported", "contracts"] {
        let folder = proofs.join("harness").join(name);
        if name == "unsupported" && !folder.exists() && catalog::UNSUPPORTED.is_empty() {
            continue;
        }
        let files: BTreeSet<PathBuf> = std::fs::read_dir(&folder)
            .unwrap()
            .map(|item| item.unwrap().path())
            .collect();
        let ids: BTreeSet<PathBuf> = registry(Stage::Verify)
            .iter()
            .map(|c| proofs.join(&c.path))
            .filter(|p| p.parent() == Some(folder.as_path()))
            .collect();
        assert_eq!(files, ids);
    }
    for c in registry(Stage::Verify) {
        let source = std::fs::read_to_string(proofs.join(&c.path)).unwrap();
        match c.suite {
            Suite::Unsupported(reason) => assert_eq!(
                crate::program::translate(&source).err().as_deref(),
                Some(reason),
                "{}",
                c.id
            ),
            Suite::Contract(n, _) => assert_eq!(
                crate::program::translate(&source).unwrap().claims.len(),
                n,
                "{}",
                c.id
            ),
            _ => {}
        }
    }
    for &(name, diagnostic) in catalog::PURE_BOUNDARIES {
        let path = if name == "closure" {
            proofs.join("closures/local.ts")
        } else if name == "finally" {
            proofs.join("blocks/finally.ts")
        } else {
            proofs.join(format!("harness/contracts/{name}.ts"))
        };
        let source = std::fs::read_to_string(&path).unwrap();
        assert_eq!(
            crate::program::translate(&source).err().as_deref(),
            Some(diagnostic),
            "{}",
            path.display()
        );
    }
    let originals: BTreeSet<_> = std::fs::read_dir(&proofs)
        .unwrap()
        .map(|p| p.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "ts"))
        .collect();
    let registered: BTreeSet<_> = registry(Stage::Verify)
        .into_iter()
        .map(|c| proofs.join(c.path))
        .filter(|p| p.parent() == Some(proofs.as_path()))
        .collect();
    assert_eq!(originals, registered);
}

#[test]
fn syntax_evidence_requires_reachable_nodes_and_successful_parsing() {
    use tsc_syntax::SyntaxKind as K;
    let mut s = syntax::Seen::default();
    s.include("plain.ts", "/* class Unused {} */ const x = 'await f()';")
        .unwrap();
    assert!(!s.ast.contains(&K::ClassDeclaration));
    assert!(!s.lexed.contains(&K::AwaitKeyword));
    assert!(s.lexed.contains(&K::MultiLineCommentTrivia));
    assert!(!s.ast.contains(&K::MultiLineCommentTrivia));
    assert!(s.include("broken.ts", "class {").is_err());
    assert!(!s.ast.contains(&K::ClassDeclaration));
    s.include(
        "doc.js",
        "/** @param {number} n value */ function f(n) { return n; }",
    )
    .unwrap();
    assert!(s.ast.contains(&K::JSDocParameterTag));
    s.include("view.tsx", "const element = <ui:icon />;")
        .unwrap();
    assert!(s.ast.contains(&K::JsxSelfClosingElement));
    s.include("space.tsx", "const tag = <div>\n  </div>;")
        .unwrap();
    assert!(s.ast.contains(&K::JsxText));
    assert!(s.lexed.contains(&K::JsxTextAllWhiteSpaces));
    assert!(!s.ast.contains(&K::JsxTextAllWhiteSpaces));
}

#[test]
fn syntax_probes_keep_known_holes_explicit() {
    use tsc_syntax::SyntaxKind as K;
    let mut s = syntax::Seen::default();
    for file in catalog::PROBES {
        let path = ROOT.join("proofs/harness/syntax").join(file);
        s.include(file, &std::fs::read_to_string(path).unwrap())
            .unwrap();
    }
    let missing: BTreeSet<_> = syntax::inventory()
        .filter(|k| {
            !matches!(syntax::group(*k), "internal" | "recovery" | "trivia")
                && !s.ast.contains(k)
                && !s.lexed.contains(k)
        })
        .collect();
    assert_eq!(
        missing,
        BTreeSet::from([
            K::JSDocCommentTextToken,
            K::BacktickToken,
            K::HashToken,
            K::ImportTypeAssertionContainer,
            K::JSDocMemberName,
            K::JSDocUnknownType,
            K::JSDocFunctionType,
            K::JSDocNamepathType,
            K::JSDocAuthorTag,
            K::JSDocClassTag,
            K::JSDocEnumTag,
        ])
    );
    assert!(s.ast.len() >= 268);
    for kind in [
        K::SingleLineCommentTrivia,
        K::MultiLineCommentTrivia,
        K::ShebangTrivia,
        K::NewLineTrivia,
        K::WhitespaceTrivia,
        K::JsxTextAllWhiteSpaces,
    ] {
        assert!(s.lexed.contains(&kind), "missing {kind:?}");
    }
}

#[test]
fn repetitions_do_not_multiply_coverage_or_hide_changed_input() {
    let opts = options(&["--syntax", "--case", "valid", "--repeat", "2"]).unwrap();
    let cases = opts.select().unwrap();
    let temp = tempfile::tempdir().unwrap();
    let run = Run {
        work: temp.path(),
        proofs: &ROOT.join("proofs"),
        reference: Path::new("never-run"),
        stage: opts.stage,
        verbose: false,
        model: crate::proof::Model::Batch,
    };
    let mut rows = measure(&run, &cases, 2);
    let result = report::build(&opts, &rows, None, 10, None).unwrap();
    assert_eq!(result["ok"], true);
    assert_eq!(
        result["syntax"]["kinds"]["FunctionDeclaration"]["files"]["parsed"],
        1
    );
    assert_eq!(result["coverage"]["proved"], 0);
    assert_eq!(result["performance"]["elapsed"]["n"], 2);
    rows[1].row.fingerprint.push('a');
    let changed = report::build(&opts, &rows, None, 10, None).unwrap();
    assert_eq!(changed["ok"], false);
    assert_eq!(changed["changed_inputs"][0], "valid");
}

#[test]
fn strict_engine_check_fails_without_counting_known_differences_as_matches() {
    let mut opts = options(&["--node", "--case", "for-await", "--strict"]).unwrap();
    let cases = opts.select().unwrap();
    let rows = [Sample {
        case: &cases[0],
        iteration: 1,
        row: Row {
            result: Observed {
                status: "known-difference",
                matched_js: 52,
                node_differences: vec![serde_json::json!({"name":"sync-nextError"})],
                ..Default::default()
            },
            ..Default::default()
        },
    }];
    // Building reports from fixed observations should not execute a script.
    let report = report::build(&opts, &rows, Some(50), 3, None).unwrap();
    assert_eq!(report["ok"], false);
    assert_eq!(report["strict_failures"], 1);
    assert_eq!(report["coverage"]["node_matches"], 52);
    assert_eq!(report["coverage"]["node_differences"], 1);
    opts.strict = false;
    assert_eq!(
        report::build(&opts, &rows, Some(50), 3, None).unwrap()["ok"],
        true
    );
}

#[test]
fn count_generic_input_domains_once_and_compare_each_position() {
    let opts = options(&["--case", "generics/returnType", "--repeat", "2"]).unwrap();
    let cases = opts.select().unwrap();
    let mut rows = [1, 2].map(|iteration| Sample {
        case: &cases[0],
        iteration,
        row: Row {
            result: Observed {
                status: "proved",
                proved: 3,
                generic_inputs: Some(vec![true, false, true]),
                ..Default::default()
            },
            ..Default::default()
        },
    });
    let build = |rows: &[Sample<'_>]| report::build(&opts, rows, None, 10, None).unwrap();
    let result = build(&rows);
    assert_eq!(result["ok"], true);
    assert_eq!(result["coverage"]["generic_domains"], 3);
    assert_eq!(result["coverage"]["empty_generic_domains"], 1);
    rows[1].row.result.generic_inputs = Some(vec![true, true, false]);
    let result = build(&rows);
    assert_eq!(result["ok"], false);
    assert_eq!(result["changed_results"][0], "generics/returnType");
}

#[test]
fn compare_predicate_inputs_and_normal_returns_independently() {
    let opts = options(&["--case", "objects/assertAlwaysThrows", "--repeat", "2"]).unwrap();
    let cases = opts.select().unwrap();
    let mut rows = [1, 2].map(|iteration| Sample {
        case: &cases[0],
        iteration,
        row: Row {
            result: Observed {
                status: "proved",
                proved: 2,
                predicate_inputs: Some(vec![true, true]),
                normal_returns: Some(vec![true, false]),
                ..Default::default()
            },
            ..Default::default()
        },
    });
    let build = |rows: &[Sample<'_>]| report::build(&opts, rows, None, 10, None).unwrap();
    let result = build(&rows);
    assert_eq!(result["ok"], true);
    let coverage = &result["coverage"];
    assert_eq!(coverage["generic_domains"], 0);
    assert_eq!(coverage["predicate_domains"], 2);
    assert_eq!(coverage["empty_predicate_domains"], 0);
    assert_eq!(coverage["normal_return_checks"], 2);
    assert_eq!(coverage["no_normal_returns"], 1);
    rows[1].row.result.normal_returns = Some(vec![false, true]);
    assert_eq!(
        build(&rows)["changed_results"][0],
        "objects/assertAlwaysThrows"
    );
    rows[1].row.result.normal_returns = Some(vec![true, false]);
    rows[1].row.result.predicate_inputs = Some(vec![true, false]);
    assert_eq!(
        build(&rows)["changed_results"][0],
        "objects/assertAlwaysThrows"
    );
}

#[test]
fn track_missing_claims_and_different_evidence_on_repeats() {
    let opts = options(&["--case", "control/for", "--repeat", "2"]).unwrap();
    let cases = opts.select().unwrap();
    let mut rows = [1, 2].map(|iteration| Sample {
        case: &cases[0],
        iteration,
        row: Row {
            result: Observed {
                status: "proved",
                proved: 1,
                ..Default::default()
            },
            ..Default::default()
        },
    });
    let build = |rows: &[Sample<'_>]| report::build(&opts, rows, None, 10, None).unwrap();
    let result = build(&rows);
    assert_eq!(result["ok"], true);
    assert_eq!(result["coverage"]["expected_claims"], 1);
    assert_eq!(result["performance"]["checked_claims"], 2);
    assert_eq!(
        result["performance"]["checked_claims_per_minute"],
        12_000_000.0
    );
    let with_cold = report::build(&opts, &rows, Some(30), 10, None).unwrap();
    assert_eq!(
        with_cold["performance"]["cold_checked_claims_per_minute"],
        3_000_000.0
    );
    rows[1].row.result.detail.push("changed".into());
    let result = build(&rows);
    assert_eq!(result["changed_results"][0], "control/for");
    assert_eq!(result["ok"], false);
    rows[0].row.error = Some("missing evidence".into());
    let result = build(&rows);
    assert_eq!(result["coverage"]["unaccounted"], 1);
    assert_eq!(result["coverage"]["claims"], 0);
    assert_eq!(result["coverage"]["unknown"], 0);
    assert_eq!(result["ok"], false);
}

#[test]
fn syntax_groups_separate_positive_and_negative_cases() {
    use tsc_syntax::SyntaxKind as K;
    let opts = options(&["--case", "control/for", "--case", "control/loopFault"]).unwrap();
    let cases = opts.select().unwrap();
    let mut rows = [0, 1].map(|i| Sample {
        case: &cases[i],
        iteration: 1,
        row: Row::default(),
    });
    rows[0].row.seen.ast.insert(K::FunctionDeclaration);
    rows[0].row.seen.lexed.insert(K::ReturnKeyword);
    rows[0].row.result.status = "proved";
    rows[0].row.result.proved = 1;
    rows[1].row.seen.ast.insert(K::BreakStatement);
    rows[1].row.result.status = "refuted";
    rows[1].row.result.refuted = 1;
    let result = report::build(&opts, &rows, None, 10, None).unwrap();
    assert_eq!(result["ok"], true);
    let s = &result["syntax"];
    assert_eq!(s["ast"], 2);
    assert_eq!(s["ast_or_scanner"], 3);
    assert_eq!(s["groups"]["node"]["proved"], 1);
    assert_eq!(s["groups"]["node"]["refuted"], 1);
    assert_eq!(s["in_operational_cases"], 0);
    assert_eq!(s["scanner_only"][0], "ReturnKeyword");
    assert_eq!(s["outside_positive_cases"][0], "BreakStatement");
}

#[test]
fn pure_selection_is_explicit_and_closed() -> Result<()> {
    let cases = options(&["--pure"])?.select()?;
    assert!(cases.iter().any(|c| c.id == "project/main"));
    assert!(cases.iter().any(|c| c.id == "runtime/pureFault"));
    for name in ["unique", "quoted"] {
        assert!(!cases.iter().any(|c| c.id == name));
        assert!(catalog::runtime(name));
    }
    for args in [
        &["--pure", "--case", "unique"][..],
        &["--pure", "--node"],
        &["--pure", "--pure"],
    ] {
        assert!(options(args).and_then(|o| o.select()).is_err());
    }
    Ok(())
}

#[test]
fn source_only_cases_exclude_execution_proofs() -> Result<()> {
    let cases = options(&["--type-level"])?.select()?;
    for id in [
        "generics/returnType",
        "generics/pairType",
        "generics/signedZero",
        "types/template",
        "types/remap",
        "types/utilitiesShadow",
        "types/sequenceIndex",
        "types/sequenceUtilitiesFault",
        "types/typeQuery",
        "types/typeQueryFault",
        "types/stringMapping",
        "variance/broken",
    ] {
        assert!(cases.iter().any(|c| c.id == id));
    }
    assert!(cases
        .iter()
        .all(|c| matches!(c.suite, Suite::Operation(f, _) if f.type_only())));
    for args in [
        &["--type-level", "--case", "generics/generic"][..],
        &["--type-level", "--node"],
        &["--pure", "--type-level"],
        &["--type-level", "--type-level"],
    ] {
        assert!(options(args).and_then(|o| o.select()).is_err(), "{args:?}");
    }
    Ok(())
}

#[test]
fn string_receiver_checks_require_a_distinct_proof() -> Result<()> {
    let typed = options(&["--pure-text"])?.select()?;
    let strict = options(&["--pure"])?.select()?;
    for id in [
        "pureText/guarded",
        "pureText/first",
        "pureText/guardedIndex",
    ] {
        assert!(typed.iter().any(|c| c.id == id));
    }
    assert!(strict.iter().any(|c| c.id == "project/twiceSum"));
    assert!(typed.iter().all(|c| !strict.iter().any(|s| c.id == s.id)));
    for args in [
        &["--pure-text", "--case", "quoted"][..],
        &["--pure-text", "--pure"],
        &["--pure-text", "--node"],
        &["--pure-text", "--type-level"],
    ] {
        assert!(options(args).and_then(|o| o.select()).is_err(), "{args:?}");
    }
    Ok(())
}
