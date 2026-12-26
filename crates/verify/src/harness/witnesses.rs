//! Pin observable exception sites, argument order and concrete witnesses.
use super::catalog::Expected::{self, Specifications, Violations};
use crate::{proof, Result};

pub(super) fn check(
    name: &str,
    expected: Expected,
    runtime: bool,
    report: &proof::Report,
) -> Result<()> {
    if !report.translated.is_empty() {
        return Err(format!(
            "independent source coverage regressed: {name}.ts ({})",
            report.translated.join(", ")
        )
        .into());
    }
    if name == "pureText/length"
        && !report
            .certificate
            .contains("#print axioms runtime_ambiguous0\n")
    {
        return Err("missing signed-zero ambiguity for string length".into());
    }
    if super::catalog::pure_text(name) {
        for lemma in [
            "certified",
            "follows",
            "inputs",
            "receiver",
            "index",
            "unchanged",
            "results",
        ] {
            if lemma == "results" && matches!(expected, Violations(_)) {
                continue;
            }
            if !report
                .certificate
                .contains(&format!("#print axioms text_{lemma}\n"))
            {
                return Err(format!("missing text_{lemma} in {name}.ts").into());
            }
        }
    }
    if super::catalog::pure(name) {
        pure(name, expected, report)?;
    }
    if matches!(name, "recursion" | "runtime/recursionFault") {
        let required = if name == "recursion" {
            &[
                "countdown0",
                "countdown2",
                "countdown6",
                "clients",
                "client_pure",
                "eventually",
            ][..]
        } else {
            &[
                "countdown0",
                "countdown2",
                "countdown4",
                "cause0",
                "cause1",
                "eventually",
            ][..]
        };
        if required.iter().any(|t| {
            !report
                .certificate
                .contains(&format!("#print axioms runtime_{t}\n"))
        }) || report.certificate.contains("#print axioms runtime_bound\n")
        {
            return Err(format!("missing input-dependent recursion proof in {name}.ts").into());
        }
    }
    if runtime {
        let needed = match expected {
            Specifications(0, 0) => "runtime_decision",
            Specifications(..) => "runtime_typed",
            Violations(_) => "runtime_refuted",
        };
        if !report
            .certificate
            .contains(&format!("#print axioms {needed}\n"))
        {
            return Err(format!("missing {needed} in {name}.ts").into());
        }
        if name == "runtime/quality"
            && ["runtime_ambiguous0", "runtime_post_fault1"]
                .iter()
                .any(|item| {
                    !report
                        .certificate
                        .contains(&format!("#print axioms {item}\n"))
                })
        {
            return Err("missing independent contract counterexamples".into());
        }
    }
    if name == "genericDataFault"
        && report.messages
            != ["readEntry: counterexample ({ key: 1n, value: 0n }), postcondition false"]
    {
        return Err("incorrect type substitution or field order".into());
    }
    if name == "interfaceFault"
        && report.messages != ["difference: counterexample ({ x: 1n, y: 0n }), postcondition false"]
    {
        return Err("inherited property was lost from counterexample".into());
    }
    if name == "tupleTypeFault"
        && report.messages != ["labeled: counterexample (undefined), postcondition false"]
    {
        return Err("missing optional tuple alternative".into());
    }
    if matches!(name, "inferElementFault" | "callableTypeFault")
        && report.messages != ["positive: counterexample (0n), postcondition false"]
    {
        return Err("incorrect inferred argument, projection or fallback".into());
    }
    if name == "templateKeyFault"
        && report.messages != ["horizontal: counterexample (\"moveY\"), postcondition false"]
    {
        return Err("incorrect template literal type witness".into());
    }
    if name == "recordIndexFault"
        && report.messages
            != ["chosen: counterexample ({ x: 1n, y: 0n }, \"y\"), postcondition false"]
    {
        return Err("incorrect computed key or record argument".into());
    }
    if name == "mappedTypeFault"
        && report.messages != ["swapped: counterexample ({ x: 1n, y: 0n }), postcondition false"]
    {
        return Err("incorrect mapped property counterexample".into());
    }
    if name == "indexedTypeFaults"
        && report.messages
            != [
                "horizontal: counterexample (\"y\"), postcondition false",
                "wrong: counterexample ({ x: 1n, y: 0n }), postcondition false",
            ]
    {
        return Err("incorrect key or indexed field domain".into());
    }
    if name == "stepValueFaults"
        && report.messages
            != [
                "behind: counterexample (0n), postcondition false",
                "same: counterexample (-0), postcondition false",
            ]
    {
        return Err("unexpected prefix or postfix value".into());
    }
    if name == "localStepFaults"
        && report.messages
            != [
                "backwards: counterexample (0n), postcondition false",
                "roundtrip: counterexample (-0), postcondition false",
            ]
    {
        return Err("unexpected numeric update or loss of signed zero".into());
    }
    if name == "localWriteFaults" && report.messages != [
        "overwritten: counterexample (0n), postcondition false",
        "discardedUpdate: counterexample (0n), division or remainder by zero in implementation",
        "contractWrite: counterexample (0n), division or remainder by zero in contract",
    ] {
        return Err("assignment lost a value or changed its exception site".into());
    }
    if name == "sequenceFaults"
        && report.messages
            != [
                "discarded: counterexample (0n), division or remainder by zero in implementation",
                "statement: counterexample (0n), division or remainder by zero in implementation",
                "precedence: counterexample (0n), postcondition false",
            ]
    {
        return Err("incorrect evaluation order or missing discarded failure".into());
    }
    if name == "assertionFaults"
        && (!report.certificate.contains("ECMA.projection_mismatch") || report.messages
            != [
                "discard: counterexample (undefined), postcondition false",
                "reciprocal: counterexample (0n), division or remainder by zero in implementation",
                "altered: counterexample (0n), postcondition false",
                "cast: counterexample (undefined), narrowed value has the wrong type in implementation",
                "isPresent: counterexample (0n), postcondition false",
            ])
    {
        return Err(format!(
            "unexpected erased annotation witness: {:?}",
            report.messages
        )
        .into());
    }
    if name == "bitwiseFaults"
        && report.messages
            != [
                "power: counterexample (0n, -1n), negative BigInt exponent in implementation",
                "identity: counterexample (NaN), postcondition false",
                "halve: counterexample (-1n), postcondition false",
                "nonzero: counterexample (0n), negative BigInt exponent in contract",
            ]
    {
        return Err(format!("unexpected numeric operator witness: {:?}", report.messages).into());
    }
    if name == "textOptionalFaults" && report.messages != [
        "found: counterexample (\"\", NaN), postcondition false",
        "hazard: counterexample (\"\", 0n), division or remainder by zero in implementation",
    ] {
        return Err(format!("unexpected optional access witness: {:?}", report.messages).into());
    }
    if name == "rawTemplateFault" && report.messages != [
        "escaped: counterexample (\"\"), postcondition false",
        "overflow: counterexample (string(length 9007199254740991)), string exceeds the UTF-16 length limit in implementation",
    ] {
        return Err(format!("unexpected raw template witness: {:?}", report.messages).into());
    }
    if name == "textTemplateFaults" && report.messages != [
        "spelling: counterexample (false), postcondition false",
        "overflow: counterexample (string(length 9007199254740991)), string exceeds the UTF-16 length limit in implementation",
        "append: counterexample (string(length 9007199254740991)), string exceeds the UTF-16 length limit in implementation",
    ] {
        return Err(format!("unexpected template witness: {:?}", report.messages).into());
    }
    if name == "textLimit" {
        for message in &report.messages {
            let location = if message.starts_with("echo:") {
                "contract"
            } else {
                "implementation"
            };
            if !message.contains("string(length 9007199254740991)")
                || !message.ends_with(&format!(
                    "string exceeds the UTF-16 length limit in {location}"
                ))
            {
                return Err(format!("unexpected string boundary witness: {message}").into());
            }
        }
    }
    if name == "codePointFaults"
        && report.messages
            != [
                "exists: counterexample (\"\"), postcondition false",
                "scalar: counterexample (), postcondition false",
                "trail: counterexample (), postcondition false",
                "eager: counterexample (\"\", []), index out of bounds in implementation",
                "partial: counterexample (\"\", []), index out of bounds in contract",
            ]
    {
        return Err(format!("unexpected code point failure: {:?}", report.messages).into());
    }
    if name == "lastIndexFaults"
        && report.messages
            != [
                "overlap: counterexample (), postcondition false",
                "nanPosition: counterexample (), postcondition false",
                "negative: counterexample (), postcondition false",
                "empty: counterexample (\"\"), postcondition false",
                "eager: counterexample (), division or remainder by zero in implementation",
            ]
    {
        return Err(format!("unexpected backward search failure: {:?}", report.messages).into());
    }
    if name == "textBoundaryFaults"
        && report.messages
            != [
                "negative: counterexample (), postcondition false",
                "defaultEnd: counterexample (), postcondition false",
                "tooLong: counterexample (), postcondition false",
                "receiverFault: counterexample ([]), index out of bounds in implementation",
                "endFault: counterexample (), division or remainder by zero in implementation",
            ]
    {
        return Err(format!("unexpected string boundary failure: {:?}", report.messages).into());
    }
    if name == "textUnitFaults"
        && report.messages
            != [
                "unsafe: counterexample (\"\"), postcondition false",
                "backwards: counterexample (\"a\"), postcondition false",
                "tooLarge: counterexample (), postcondition false",
                "trailing: counterexample (\"\"), index out of bounds in contract",
                "eager: counterexample (\"\", []), index out of bounds in implementation",
            ]
    {
        return Err(format!("unexpected UTF-16 failure: {:?}", report.messages).into());
    }
    if name == "textSearchFaults"
        && report.messages
            != [
                "emptyAtEnd: counterexample (\"\"), postcondition false",
                "negative: counterexample (\"ab\", \"a\"), postcondition false",
                "absolute: counterexample (), postcondition false",
                "needleFault: counterexample ([]), index out of bounds in implementation",
                "offsetFault: counterexample ([]), index out of bounds in implementation",
            ]
    {
        return Err(format!("unexpected string search failure: {:?}", report.messages).into());
    }
    if name == "arrayMembershipFaults"
        && report.messages
            != [
                "strict: counterexample ([NaN], NaN), postcondition false",
                "relative: counterexample ([0n, 0n]), postcondition false",
                "signed: counterexample ([0.0]), postcondition false",
                "eager: counterexample ([]), division or remainder by zero in implementation",
                "offset: counterexample ([], \"\", []), index out of bounds in implementation",
            ]
    {
        return Err(format!("unexpected array search failure: {:?}", report.messages).into());
    }
    if name == "whileFaults"
        && report.messages
            != [
                "pastEnd: counterexample ([]), index out of bounds in implementation",
                "discarded: counterexample ([0n]), division or remainder by zero in implementation",
                "count: counterexample ([false]), postcondition false",
                "trivial: counterexample ([]), division or remainder by zero in contract",
            ]
    {
        return Err(format!("unexpected while loop failure: {:?}", report.messages).into());
    }
    if name == "positionLoopFaults"
            && report.messages != [
                "unchecked: counterexample ([0n], []), index out of bounds in implementation",
                "next: counterexample ([0n]), index out of bounds in implementation",
                "second: counterexample ([0n, 0n]), division or remainder by zero in implementation",
                "skipped: counterexample ([1n]), postcondition false",
            ]
        {
            return Err(format!("unexpected counted loop failure: {:?}", report.messages).into());
        }
    if name == "capturedLoopFaults"
            && report.messages != [
                "repeated: counterexample ([0n, 1n]), postcondition false",
                "reset: counterexample (0n, [1n, 0n]), postcondition false",
                "prepare: counterexample ([], 0n), division or remainder by zero in implementation",
                "scaleAll: counterexample (0n, [0n]), division or remainder by zero in implementation",
            ]
        {
            return Err(format!("unexpected captured loop failure: {:?}", report.messages).into());
        }
    if name == "indexedReduceFaults"
            && report.messages != [
                "wrongOffset: counterexample ([0n]), postcondition false",
                "secondStep: counterexample ([0n, 0n]), division or remainder by zero in implementation",
                "dot: counterexample ([0n], []), index out of bounds in implementation",
                "check: counterexample ([0n]), division or remainder by zero in contract",
            ]
        {
            return Err(format!("unexpected indexed reduction failure: {:?}", report.messages).into());
        }
    if name == "positionFaults"
        && report.messages
            != [
                "unchecked: counterexample ([0n], []), index out of bounds in implementation",
                "oneBased: counterexample ([false]), postcondition false",
                "first: counterexample ([0n]), division or remainder by zero in implementation",
                "echo: counterexample ([0n]), division or remainder by zero in contract",
            ]
    {
        return Err(format!("unexpected callback failure: {:?}", report.messages).into());
    }
    if name == "earlyFaults" && report.messages != [
            "conditionFault: counterexample ([0n]), division or remainder by zero in implementation",
            "hitFault: counterexample ([0n]), division or remainder by zero in implementation",
            "missFault: counterexample ([]), index out of bounds in implementation",
            "oneBased: counterexample ([0n]), postcondition false",
        ] {
            return Err(format!("unexpected early-return failure: {:?}", report.messages).into());
        }
    if name == "loopStepFaults" && report.messages != [
            "overwritten: counterexample ([0n]), division or remainder by zero in implementation",
            "unused: counterexample ([0n]), division or remainder by zero in implementation",
            "wrongOrder: counterexample ([1n]), postcondition false",
        ] {
            return Err(format!("loop evaluation order changed: {:?}", report.messages).into());
        }
    if name == "indexFault"
        && report.messages
            != [
                "divide: counterexample ([0n]), division or remainder by zero in implementation",
                "sales: counterexample (0n, [1n]), postcondition false",
            ]
    {
        return Err(format!("unexpected loop failure: {:?}", report.messages).into());
    }
    if name == "callFault"
            && report.messages != [
                "eager: counterexample (0n), division or remainder by zero in implementation",
                "conversionFirst: counterexample (NaN), BigInt requires a finite integer in implementation",
                "divisionFirst: counterexample (NaN), division or remainder by zero in implementation",
                "takeFirst: proved"
            ]
        {
            return Err(format!("source argument order changed: {:?}", report.messages).into());
        }

    let required = if report.failures > 0 {
        "javascript_refuted"
    } else {
        "javascript_correct"
    };
    if !report
        .certificate
        .contains(&format!("#print axioms {required}\n"))
    {
        return Err(format!("missing {required} in {name}.ts").into());
    }
    Ok(())
}

pub(super) fn pure(name: &str, expected: Expected, report: &proof::Report) -> Result<()> {
    for theorem in [
        "pure",
        "isolated",
        "no_access",
        "unchanged",
        "always",
        "pure_results",
    ] {
        if theorem == "pure_results" && matches!(expected, Violations(_)) {
            continue;
        }
        if !report
            .certificate
            .contains(&format!("#print axioms runtime_{theorem}\n"))
        {
            return Err(format!("missing runtime_{theorem} in {name}.ts").into());
        }
    }
    Ok(())
}
