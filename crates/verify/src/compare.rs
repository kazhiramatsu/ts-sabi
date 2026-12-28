//! Check the universal model, then compare finite predictions with both binaries.
use crate::{compiler, lean, output_text, program, proof, tsc, typecheck, Result, ROOT};
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::process::ExitCode;

fn binary64(rank: &str) -> Result<f64> {
    if rank == "nan" {
        return Ok(f64::NAN);
    }
    if rank == "-0" {
        return Ok(-0.0);
    }
    let signed: i64 = rank.parse()?;
    let mag = signed.unsigned_abs();
    if mag > f64::INFINITY.to_bits() {
        return Err(format!("invalid number rank: {rank}").into());
    }
    let value = f64::from_bits(mag);
    Ok(if signed < 0 { -value } else { value })
}

fn check_results<const N: usize>(
    inputs: &str,
    results: [(&str, f64); N],
    predictions: &[&str],
) -> Result<()> {
    if results.len() != predictions.len() {
        return Err("missing binary64 operation".into());
    }
    for ((op, actual), rank) in results.into_iter().zip(predictions) {
        let predicted = binary64(rank)?;
        if !(actual.to_bits() == predicted.to_bits() || actual.is_nan() && predicted.is_nan()) {
            return Err(format!(
                "binary64 mismatch for {op}({inputs}): Lean={predicted:?}, f64={actual:?}"
            )
            .into());
        }
    }
    Ok(())
}

fn check_number(x: &str, y: &str, predictions: &[&str]) -> Result<()> {
    let a = binary64(x)?;
    let b = binary64(y)?;
    let (small, large) = if a.is_nan() || b.is_nan() {
        (f64::NAN, f64::NAN)
    } else if a.total_cmp(&b).is_le() {
        (a, b)
    } else {
        (b, a)
    };
    check_results(
        &format!("{a:?}, {b:?}"),
        [
            ("+", a + b),
            ("-", a - b),
            ("*", a * b),
            ("/", a / b),
            ("%", a % b),
            ("min", small),
            ("max", large),
        ],
        predictions,
    )
}

fn check_unary(x: &str, predictions: &[&str]) -> Result<()> {
    let a = binary64(x)?;
    let [values @ .., integer, safe] = predictions else {
        return Err("missing number classifications".into());
    };
    let is_integer = a.is_finite() && a.trunc() == a;
    if is_integer != integer.parse::<bool>()?
        || (is_integer && a.abs() < 9007199254740992.0) != safe.parse::<bool>()?
    {
        return Err(format!("integer classification differs for {a:?}").into());
    }
    // JS rounds negative halves toward +infinity. Rust rounds away from
    // zero. Truncation implements the JS tie rule and preserves -0.
    let nearest = if a.fract() == -0.5 {
        a.trunc()
    } else {
        a.round()
    };
    check_results(
        &format!("{a:?}"),
        [
            ("trunc", a.trunc()),
            ("floor", a.floor()),
            ("ceil", a.ceil()),
            ("round", nearest),
            ("abs", a.abs()),
            ("sign", if a == 0.0 { a } else { a.signum() }),
        ],
        values,
    )
}

#[derive(Default)]
struct Matrix<'a> {
    pairs: BTreeSet<(&'a str, &'a str)>,
    lines: Vec<String>,
    errors: BTreeSet<usize>,
}

impl<'a> Matrix<'a> {
    fn push(&mut self, left: &'a str, right: &'a str) -> Result<usize> {
        if self.lines.is_empty() {
            self.lines.push("declare function value<T>(): T;".into());
        }
        if !self.pairs.insert((left, right)) {
            return Err("duplicate prediction".into());
        }
        Ok(self.pairs.len())
    }

    fn complete(&self, left: &BTreeSet<&str>, right: &BTreeSet<&str>) -> bool {
        self.pairs.len() == left.len() * right.len()
            && self
                .pairs
                .iter()
                .all(|(l, r)| left.contains(l) && right.contains(r))
    }

    fn dimensions(&self, rows: usize, columns: usize) -> bool {
        let left: BTreeSet<_> = self.pairs.iter().map(|p| p.0).collect();
        let right: BTreeSet<_> = self.pairs.iter().map(|p| p.1).collect();
        left.len() == rows && right.len() == columns && self.complete(&left, &right)
    }

    fn check(&self, binary: &Path, file: &Path, structural: bool) -> Result<String> {
        let out = tsc(binary, file)?;
        let status = out.status;
        let text = output_text(out)?;
        let mut found = BTreeSet::new();
        let prefix = format!("{}(", file.file_name().unwrap().to_string_lossy());
        for line in text.lines() {
            if !found.is_empty() && line.starts_with("  ") {
                continue;
            }
            let Some((n, code)) = line
                .strip_prefix(&prefix)
                .and_then(|s| s.split_once(",7): error TS"))
                .and_then(|(n, rest)| rest.split_once(": ").map(|(code, _)| (n, code)))
                .filter(|(_, code)| {
                    *code == "2322" || structural && matches!(*code, "2741" | "2739")
                })
            else {
                return Err(format!("{}: unexpected diagnostic: {line}", binary.display()).into());
            };
            if !found.insert(n.parse::<usize>()?) {
                return Err(format!("duplicate diagnostic TS{code}: {line}").into());
            }
        }
        if let Some(n) = found.symmetric_difference(&self.errors).next() {
            return Err(format!(
                "{} {}:{n}: expected assignment error={}, got {}",
                binary.display(),
                file.display(),
                self.errors.contains(n),
                self.lines
                    .get(n.saturating_sub(1))
                    .map_or("unknown line", String::as_str)
            )
            .into());
        }
        if !(if self.errors.is_empty() {
            status.success()
        } else {
            matches!(status.code(), Some(1 | 2))
        }) {
            return Err(format!("{}: {status}", binary.display()).into());
        }
        Ok(text)
    }
}

fn check_comparisons(work: &Path, proofs: &Path, reference: &Path) -> Result<()> {
    let read = |name: &str| -> Result<_> {
        let source = fs::read_to_string(proofs.join(format!("{name}.ts")))?;
        let snapshot = work.join("comparison.ts");
        fs::write(&snapshot, &source)?;
        typecheck(reference, &snapshot)?;
        typecheck(&compiler(), &snapshot)?;
        let program = program::translate(&source)?;
        Ok((source, program))
    };
    use proof::Relation::{Equivalent, Refinement};
    for (relation, old, new, expected) in [
        (Equivalent, "unique", "versions/refactor", None),
        (Equivalent, "conditionalLoops", "versions/forOf", None),
        (Equivalent, "positionLoops", "indexedReduce", None),
        (Equivalent, "whileLoops", "positionLoops", None),
        (Equivalent, "earlyReturn", "versions/queries", None),
        (Equivalent, "aggregates", "versions/fused", None),
        (Equivalent, "recursion", "versions/recurrences", None),
        (Equivalent, "ambiguous", "versions/precise", None),
        (Equivalent, "partialSpec", "versions/relaxed", None),
        (
            Equivalent,
            "versions/preserveZero",
            "versions/eraseSign",
            Some("copy: different results for (-0)"),
        ),
        (
            Equivalent,
            "versions/bounded", "versions/increment",
            Some("advance: different results for (0n)\nincrement: function added"),
        ),
        (
            Equivalent,
            "versions/lengthOnly", "uniqueArrays",
            Some("inc: function added\nshift: function added\nmagnitude: function added\nabsolute: function added"),
        ),
        (Refinement, "unique", "versions/refactor", None),
        (Refinement, "ambiguousLimits", "versions/strictBounds", None),
        (
            Refinement, "versions/strictBounds", "ambiguousLimits",
            Some(concat!(
                "blank: new specification accepts string(length 9007199254740991) for (), original: string exceeds the UTF-16 length limit\n",
                "noItems: new specification accepts array(length 4294967295) for (), original: array exceeds the native length limit\n",
                "reject: new specification accepts true for (string(length 9007199254740991)), original: false",
            )),
        ),
        (Refinement, "ambiguous", "versions/precise", None),
        (Refinement, "versions/bounded", "versions/increment", None),
        (Refinement, "versions/lengthOnly", "uniqueArrays", None),
        (Refinement, "versions/preserveZero", "versions/eraseSign", None),
        (
            Refinement,
            "versions/increment",
            "versions/bounded",
            Some("increment: function removed\nadvance: new specification accepts 0n for (0n), original: false"),
        ),
        (
            Refinement,
            "versions/precise",
            "ambiguous",
            Some(concat!(
                "nonnegative: new specification accepts 1n for (0n), original: false\n",
                "zero: new specification accepts -0 for (), original: false\n",
                "entry: new specification accepts { id: 0n, label: \"a\" } for (0n), original: false",
            )),
        ),
        (
            Refinement,
            "partialSpec",
            "versions/relaxed",
            Some("unit: new specification accepts 0n for (false), original: division or remainder by zero"),
        ),
    ] {
        let goal = match relation {
            Equivalent => "Source.Equivalent",
            Refinement => "Source.Refines",
        };
        println!("Comparing {old}.ts and {new}.ts for {goal}");
        let (x, before) = read(old)?;
        let (y, after) = read(new)?;
        let report = proof::compare_fixtures(work, (&before, &x), (&after, &y), relation)?;
        if report.difference.as_deref() != expected || !report.unknown.is_empty() {
            return Err(format!(
                "unexpected comparison for {old} and {new}: {:?}, unknown {:?}",
                report.difference, report.unknown
            )
            .into());
        }
        // Refinement checks only old exports. Equivalence also requires
        // inclusion in the other direction and exposes added public names.
        let exports: &[&str] = if relation == Equivalent && old == "versions/lengthOnly" && new == "uniqueArrays" {
            &["absolute: JavaScript export added", "shift: JavaScript export added"]
        } else {
            &[]
        };
        if report.export_changes != exports {
            return Err(format!("unexpected JavaScript exports for {old} and {new}: {:?}", report.export_changes).into());
        }
        if !report.export_changes.is_empty() {
            println!("JavaScript export changes: {}", report.export_changes.join(", "));
        }
        let negative=if expected.is_some() || !exports.is_empty() {"¬ "}else{""};
        let public=if relation==Equivalent {"PublicEquivalent"}else{"PublicRefines"};
        if !report.certificate.contains(&format!(
            "theorem javascript_public_comparison : {negative}Source.JavaScript.Versions.{public} "
        )) || !report.certificate.contains("#print axioms javascript_public_comparison\n"){
            return Err(format!("missing {negative}{public} for {old} and {new}").into());
        }
        match report.difference {
            Some(reason) => println!("{goal} refuted, {reason}"),
            None if relation == Equivalent => println!("Source.Equivalent and Source.Preserves proved"),
            None => println!("Source.Refines proved and client properties preserved"),
        }
    }
    Ok(())
}

fn check_project_versions(work: &Path, proofs: &Path, reference: &Path) -> Result<()> {
    use proof::Relation::{Equivalent, Refinement};
    let dir = proofs.join("project");
    for (relation, name, lost) in [
        (Equivalent, "reordered", false),
        (Refinement, "reordered", false),
        (Equivalent, "hidden", true),
        (Refinement, "hidden", true),
    ] {
        let other = dir.join(format!("{name}.ts"));
        let goal = if relation == Equivalent {
            "PublicEquivalent"
        } else {
            "PublicRefines"
        };
        println!("Comparing project/main.ts and project/{name}.ts for {goal}");
        let scratch = tempfile::tempdir_in(work)?;
        crate::project::Project::load(&other)?.check_with(scratch.path(), reference)?;
        let (first, second, report) = crate::project::compare::verify(
            work,
            &dir.join("main.ts"),
            &other,
            relation,
            true,
            proof::Model::FreshModules,
        )?;
        let expected: &[&str] = if lost {
            &["fee: project entry export removed"]
        } else {
            &[]
        };
        if (first, second) != (4, 4)
            || report.difference.is_some()
            || !report.unknown.is_empty()
            || report.export_changes != expected
        {
            return Err(format!(
                "unexpected project comparison for {name}: {:?} {:?}",
                report.difference, report.export_changes
            )
            .into());
        }
        for item in ["project_public_comparison", "emitted_public_comparison"] {
            let negated = if lost { "¬ " } else { "" };
            if !report.certificate.contains(&format!(
                "theorem {item} : {negated}Source.Project.Versions."
            )) || !report
                .certificate
                .contains(&format!("#print axioms {item}\n"))
            {
                return Err(format!("missing project comparison audit for {item}").into());
            }
        }
        if lost {
            for item in [
                "exports_forward_missing0_call",
                "exports_forward_missing0_emitted_call",
            ] {
                if !report
                    .certificate
                    .contains(&format!("#print axioms {item}\n"))
                {
                    return Err(format!("missing witness for a lost public call: {item}").into());
                }
            }
        }
    }
    Ok(())
}

fn modules() -> impl DoubleEndedIterator<Item = &'static str> {
    proof::MODELS
        .iter()
        .chain(proof::TYPE_MODELS)
        .chain(proof::ECMA_MODELS)
        .chain(proof::EFFECT_MODELS)
        .chain(proof::OBJECT_MODELS)
        .chain(proof::ASYNC_MODELS)
        .copied()
        .chain([
            "Facts",
            "Search",
            "LexicalTests",
            "ScalarTemplateTests",
            "ScalarOptionalLaws",
            "ScalarOptionalRuntime",
            "ScalarOptionalTests",
            "JavaScriptTests",
            "ProjectGraphTests",
            "ProjectModuleTests",
            "ProjectJavaScriptTests",
            "ProjectAuditTests",
            "EcmaReadTests",
            "EcmaRulesTests",
            "EcmaNativeTests",
            "EcmaStringTests",
            "EcmaExpressionTests",
            "EcmaOptionalTests",
            "EcmaSearch",
            "EcmaSplit",
            "EffectReadTests",
            "EffectSearch",
            "EffectHeapTests",
            "EffectHeapReadTests",
            "EffectHeapSearch",
            "ObjectAssignTests",
            "ObjectAssignReadTests",
            "ObjectAssignSpecReadTests",
            "ObjectClassTests",
            "ObjectProxyTests",
            "ObjectProxyAssignTests",
            "GeneratorTests",
            "GeneratorReadTests",
            "GeneratorYieldReadTests",
            "ObjectCollectionsReadTests",
            "GeneratorDelegateTests",
            "GeneratorDelegateReadTests",
            "AsyncGeneratorTests",
            "AsyncGeneratorReadTests",
            "AsyncGeneratorYieldReadTests",
            "GeneratorYieldCounterexampleTests",
            "AsyncFunctionTests",
            "AsyncReadTests",
            "AsyncChainReadTests",
            "ObjectClassReadTests",
            "ObjectClassSpecReadTests",
            "ObjectProxySpecReadTests",
            "EcmaArrayReadTests",
            "EcmaArrayMethodsReadTests",
            "EcmaArraySearchReadTests",
            "AsyncGeneratorConsumerTests",
            "NamespaceExportTests",
            "ImportTypeTests",
            "GenericCallTraceTests",
            "GenericCallTests",
            "GenericModuleTests",
            "EcmaPureTextIndexTests",
            "EcmaPureTextTests",
            "EcmaRecursiveClientTests",
            "GenericPairMachineTests",
            "GenericPairTests",
            "GenericPairBoundary",
            "GenericInputTests",
            "EcmaRecursionTests",
            "GenericFunctionMachineTests",
            "VarianceTests",
            "TypeLevelQueryTests",
            "TypeLevelTests",
            "GenericFunctionTests",
            "EcmaPurityTests",
            "JsxReducerTests",
            "WithTests",
            "JsxBodyTests",
            "OverloadTests",
            "OverloadTypeTests",
            "NamespaceProjectDirectTests",
            "NamespaceProjectTests",
            "UMDTests",
            "JsxContractsTests",
            "NamespaceAssignmentTests",
            "NamespaceMergeTests",
            "AssertionsReadTests",
            "AssertionsTypeTests",
            "TypeGuardsTests",
            "NamespaceTests",
            "NamespaceReadTests",
            "ObjectEnumEraseReadTests",
            "RegExpCaseTests",
            "ObjectEnumReadTests",
            "JsxReadTests",
            "RegExpPositionOrderTests",
            "ObjectFluentReadTests",
            "ObjectGraphFilterReadTests",
            "ObjectGraphFoldReadTests",
            "ObjectGraphEachReadTests",
            "AsyncGeneratorQueueTests",
            "RegExpPositionReadTests",
            "RegExpPositionUnicodeTests",
            "RegExpPositionTests",
            "PromiseRaceReadTests",
            "PromiseRaceTests",
            "ObjectGraphMapReadTests",
            "RegExpIndexBehindTests",
            "RegExpBehindTests",
            "ObjectGraphPatchReadTests",
            "ObjectGraphJoinReadTests",
            "RegExpIndexAheadTests",
            "ObjectGraphArrayCopyReadTests",
            "RegExpLookTests",
            "PromiseDeferredReadTests",
            "PromiseDeferredTests",
            "ObjectGraphRangeReadTests",
            "RegExpBoundaryTests",
            "ObjectGraphPatternReadTests",
            "ObjectGraphFreshReadTests",
            "RegExpIndexTests",
            "AsyncArrayFindReadTests",
            "AsyncArrayFindTests",
            "ObjectGraphCaptureReadTests",
            "ObjectGraphLiteralReadTests",
            "RegExpUnicodeTests",
            "AsyncArrayFoldReadTests",
            "AsyncArrayFoldTests",
            "ObjectGraphMergeReadTests",
            "RegExpTests",
            "RegExpReadTests",
            "ObjectGraphSpreadReadTests",
            "DisposableStackReadTests",
            "DisposableStackTests",
            "EcmaArrayMethodsExactTests",
            "AsyncUsingReadTests",
            "AsyncUsingTests",
            "ObjectGraphReadTests",
            "EcmaArraySearchExactTests",
            "AsyncIterationReadTests",
            "AsyncIterationTests",
            "EcmaArrayIndexedExactTests",
            "ObjectScriptReadTests",
            "PromiseAdoptionReadTests",
            "PromiseAdoptionTests",
            "EcmaArrayStackExactTests",
            "EcmaArraySpliceExactTests",
            "EcmaArrayRangeDecisionTests",
            "ObjectVisibilityReadTests",
            "ThenableReadTests",
            "ThenableTests",
            "EcmaArrayRangeReadTests",
            "DecoratorReadTests",
            "DecoratorTests",
            "ObjectSetterReadTests",
            "EcmaArraySpliceReadTests",
            "ObjectReceiverReadTests",
            "ResourceReadTests",
            "ResourceTests",
            "EcmaArrayStackReadTests",
            "ObjectFactoryReadTests",
            "BlockTests",
            "EcmaArraySortReadTests",
            "ObjectComputedReadTests",
            "ClosureConstructTests",
            "ObjectConstructorReadTests",
            "AsyncContractTests",
            "EcmaArrayForEachReadTests",
            "ObjectLocalReadTests",
            "GeneratorReturnTests",
            "EcmaArraySparseIterationTests",
            "EcmaArraySparseReadTests",
            "EcmaArraySparseTests",
            "ClosureReadTests",
            "ObjectStaticReadTests",
            "BitwiseTests",
            "ClosureCoreTests",
            "EcmaArrayIndexedReadTests",
            "ObjectPrototypeSpecReadTests",
            "ObjectProxyReadTests",
            "ObjectPrototypeReadTests",
            "ForInReadTests",
            "PromiseReadTests",
            "DestructureReadTests",
            "ForAwaitTests",
            "ForAwaitReadTests",
            "LoopReadTests",
            "ForOfReadTests",
            "PromiseTests",
            "PromiseCombinatorsTests",
            "PromiseCombinatorsReadTests",
            "ObjectDefineReadTests",
            "ObjectDeleteReadTests",
        ])
}

pub(crate) fn compile_differential<'a>(
    work: &Path,
    proofs: &Path,
    entries: impl Iterator<Item = &'a str>,
) -> Result<()> {
    let mut roots = BTreeSet::new();
    let mut scripts = Vec::new();
    for name in entries {
        let path = proofs.join(format!("differential/{name}.lean"));
        let text = fs::read_to_string(path)?;
        roots.extend(proof::library::dependencies(&text).map(str::to_owned));
        scripts.push((name, text));
    }
    let selected = proof::library::closure(modules(), roots)?;
    proof::library::differential(work, &selected, &scripts)
}

// Names come from the audited, topologically sorted registry. A layer
// writes distinct .oleans and can only read outputs of earlier layers.
// Validate the entire graph before starting the first child.
fn build_layers<'a>(
    models: impl IntoIterator<Item = &'a str>,
    read: impl Fn(&str) -> Result<String>,
) -> Result<Vec<Vec<&'a str>>> {
    let mut levels = std::collections::BTreeMap::<&str, usize>::new();
    let mut layers: Vec<Vec<&str>> = Vec::new();
    for name in models {
        let source = read(name)?;
        let mut level = 0;
        for import in proof::library::dependencies(&source) {
            if import == "Lean" || import.starts_with("Lean.") {
                continue;
            }
            let previous = levels
                .get(import)
                .ok_or_else(|| format!("missing or out-of-order Lean import {import} in {name}"))?;
            level = level.max(previous + 1);
        }
        if levels.insert(name, level).is_some() {
            return Err(format!("duplicate Lean module {name}").into());
        }
        if level == layers.len() {
            layers.push(Vec::new());
        }
        layers[level].push(name);
    }
    Ok(layers)
}

fn compile(
    work: &Path,
    proofs: &Path,
    models: impl IntoIterator<Item = &'static str>,
    jobs: usize,
) -> Result<()> {
    let build = |name: &str| -> Result<()> {
        let dest = work.join(format!("{name}.olean"));
        lean(
            work,
            &proofs.join(format!("{name}.lean")),
            &["-o", dest.to_str().ok_or("invalid temp path")?],
        )?;
        Ok(())
    };
    if jobs == 0 {
        return Err("expected at least one Lean worker".into());
    }
    if jobs == 1 {
        return models.into_iter().try_for_each(build);
    }
    let start = std::time::Instant::now();
    let layers = build_layers(models, |name| {
        Ok(fs::read_to_string(proofs.join(format!("{name}.lean")))?)
    })?;
    let workers = vec![work.to_owned(); jobs];
    let mut count = 0;
    for layer in &layers {
        // Join the entire layer and report errors in registry order.
        // Check.lean and the fixtures never see a partially built layer.
        let active = &workers[..jobs.min(layer.len())];
        for result in crate::harness::ordered(active, layer, |_, name| {
            build(name).map_err(|err| err.to_string())
        })? {
            result?;
            count += 1;
        }
    }
    println!(
        "Lean library: {count} modules in {} layers, up to {jobs} workers, {:.2}s",
        layers.len(),
        start.elapsed().as_secs_f64()
    );
    Ok(())
}

#[test]
fn lean_build_layers_preserve_import_order_and_unique_outputs() -> Result<()> {
    let read = |name: &str| -> Result<String> {
        Ok(match name {
            "A" => "import Std\nimport Lean\nimport Lean.Data.Json\n",
            "B" | "C" => "import A\n",
            "D" => "import A\nimport C\nimport B\n",
            "E" => "import Std\n",
            _ => "import Missing\n",
        }
        .to_owned())
    };
    assert_eq!(
        build_layers(["A", "B", "C", "D", "E"], read)?,
        [vec!["A", "E"], vec!["B", "C"], vec!["D"]]
    );
    assert!(build_layers(["B", "A"], read).is_err());
    assert!(build_layers(["A", "A"], read).is_err());
    assert!(build_layers(["A", "X"], read).is_err());
    assert!(build_layers(["A"], |_| Ok("import A\n".into())).is_err());
    Ok(())
}

// Fast check for stale or omitted names before running the Lean build.
// This follows the library's one-line namespace and theorem headers,
// including declarations in mutual blocks. Only Lean checks the proofs.
#[cfg(test)]
fn collect_theorems(text: &str, names: &mut BTreeSet<String>) {
    let mut scope = Vec::new();
    for line in text.lines().map(str::trim) {
        if let Some(ns) = line.strip_prefix("namespace ") {
            if !ns.contains(char::is_whitespace) {
                scope.push(ns);
            }
            continue;
        }
        if let Some(ns) = line.strip_prefix("end ") {
            if scope.last() == Some(&ns) {
                scope.pop();
            }
            continue;
        }
        let header = line
            .strip_prefix("@[")
            .and_then(|l| l.split_once(']'))
            .map_or(line, |(_, tail)| tail.trim_start());
        let Some(rest) = header
            .strip_prefix("theorem ")
            .or_else(|| header.strip_prefix("lemma "))
        else {
            continue;
        };
        let name = rest.split([' ', '\t', ':', '(']).next().unwrap();
        scope.push(name);
        names.insert(scope.join("."));
        scope.pop();
    }
}

#[test]
fn compiled_modules_cover_the_audit_and_are_topologically_ordered() -> Result<()> {
    let layers = build_layers(modules(), |name| {
        Ok(fs::read_to_string(
            ROOT.join(format!("proofs/{name}.lean")),
        )?)
    })?;
    assert_eq!(
        layers.iter().map(Vec::len).sum::<usize>(),
        modules().count()
    );
    assert!(layers.iter().any(|layer| layer.len() > 1));
    let mut built = BTreeSet::from(["Lean", "Std"]);
    let mut theorems = BTreeSet::new();
    for name in modules().chain(["Check"]) {
        let text = fs::read_to_string(ROOT.join(format!("proofs/{name}.lean")))?;
        for dependency in proof::library::dependencies(&text) {
            assert!(
                dependency.starts_with("Lean.") || built.contains(dependency),
                "{name} must be after {dependency}"
            );
        }
        assert!(built.insert(name), "duplicate module {name}");
        if name == "Check" {
            let mut stale = Vec::new();
            for item in text
                .lines()
                .filter_map(|l| l.strip_prefix("#print axioms "))
            {
                if !theorems.remove(item) {
                    stale.push(item);
                }
            }
            assert!(
                stale.is_empty() && theorems.is_empty(),
                "unknown or duplicate audits: {stale:?}\nmissing #print axioms: {theorems:?}"
            );
        } else {
            collect_theorems(&text, &mut theorems);
        }
    }
    Ok(())
}

fn check_audits<'a>(inventory: &str, output: &'a str) -> Result<std::str::Lines<'a>> {
    let names = inventory
        .lines()
        .filter_map(|line| line.strip_prefix("#print axioms "));
    let mut seen = BTreeSet::new();
    let mut reports = output.lines();
    for name in names {
        if !seen.insert(name) {
            return Err(format!("duplicate theorem audit: {name}").into());
        }
        let mut actual = reports
            .next()
            .ok_or_else(|| format!("missing audit for {name}"))?
            .to_owned();
        // Lean wraps long axiom lists after a comma. Only unfold indented
        // continuations of that list, then check every dependency as usual.
        while actual.ends_with(',') {
            let next = reports
                .next()
                .filter(|line| line.starts_with(' '))
                .ok_or_else(|| format!("truncated audit for {name}"))?;
            actual.push_str(next);
        }
        if proof::audited_theorem(&actual) != Some(name) {
            return Err(format!("invalid audit for {name}: {actual}").into());
        }
        println!("{actual}");
    }
    if seen.is_empty() || reports.clone().any(|line| line.starts_with('\'')) {
        return Err("unexpected theorem inventory".into());
    }
    Ok(reports)
}

#[test]
fn whole_library_audits_are_complete_and_ordered() {
    let source = "#print axioms X.good\n#print axioms X.also\n";
    let report = "'X.good' depends on axioms: [propext, Quot.sound]\n'X.also' does not depend on any axioms\n";
    let wrapped = report.replace(", ", ",\n ") + "arith\t1\n";
    assert_eq!(
        check_audits(source, &wrapped).unwrap().next(),
        Some("arith\t1")
    );
    for invalid in [
        report.replace("propext", "sorryAx"),
        report.replace("X.good", "X.also"),
        report.replace("X.also", "X.other"),
        report.replace(", ", ",\n sorryAx,\n "),
        report.replace(", ", ",\n"),
        format!("{report}{report}"),
        report.lines().next().unwrap().to_owned(),
    ] {
        assert!(check_audits(source, &invalid).is_err());
    }
    assert!(check_audits("", "").is_err());
    assert!(check_audits(&source.repeat(2), &report.repeat(2)).is_err());
}

pub fn run(full: bool, jobs: usize) -> Result<ExitCode> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let proofs = ROOT.join("proofs");
    compile(&work, &proofs, modules(), jobs)?;
    let check = proofs.join("Check.lean");
    let inventory = fs::read_to_string(&check)?;
    let output = lean(&work, &check, &["--run"])?;
    let predictions = check_audits(&inventory, &output)?;
    let mut assign = Matrix::default();
    let mut structural = Matrix::default();
    let mut record_meet = Matrix::default();
    let mut discriminant = Matrix::default();
    let mut record_union = Matrix::default();
    let mut flags = Matrix::default();
    let mut inter = Matrix::default();
    let mut guard = Matrix::default();
    let mut condition = Matrix::default();
    let mut numbers = BTreeSet::new();
    let mut unary = BTreeSet::new();
    for line in predictions {
        match line.split('\t').collect::<Vec<_>>().as_slice() {
            ["recordMeet", s, t, result] => {
                let i = record_meet.push(s, t)?;
                let ty = format!("({s} & {t})");
                if *result == "never" {
                    // TypeScript can keep a conflicting property of type
                    // never instead of reducing the whole object to never.
                    // The left type alone must fail to provide an inhabitant.
                    record_meet
                        .lines
                        .push(format!("const x{i}: {ty} = value<{s}>();"));
                    record_meet.errors.insert(record_meet.lines.len());
                } else {
                    record_meet
                        .lines
                        .push(format!("const x{i}: {ty} = value<{result}>();"));
                    record_meet
                        .lines
                        .push(format!("const y{i}: {result} = value<{ty}>();"));
                }
            }
            ["unary", x, predictions @ ..] => {
                if !unary.insert(*x) {
                    return Err("duplicate unary prediction".into());
                }
                check_unary(x, predictions)?;
            }
            ["number", x, y, predictions @ ..] => {
                if !numbers.insert((*x, *y)) {
                    return Err("duplicate numerical prediction".into());
                }
                check_number(x, y, predictions)?;
            }
            [kind @ ("assign" | "structural" | "recordUnion" | "flags"), s, t, ok @ ("true" | "false")] =>
            {
                let matrix = match *kind {
                    "assign" => &mut assign,
                    "recordUnion" => &mut record_union,
                    "flags" => &mut flags,
                    _ => &mut structural,
                };
                let i = matrix.push(s, t)?;
                matrix
                    .lines
                    .push(format!("const y{i}: {t} = value<{s}>();"));
                if *ok == "false" {
                    matrix.errors.insert(matrix.lines.len());
                }
            }
            ["inter", s, t, result] => {
                let i = inter.push(s, t)?;
                let ty = format!("({s}) & ({t})");
                inter
                    .lines
                    .push(format!("const a{i}: {result} = value<{ty}>();"));
                inter
                    .lines
                    .push(format!("const b{i}: {ty} = value<{result}>();"));
            }
            [kind @ ("guard" | "condition" | "discriminant"), s, t, yes, no] => {
                let (matrix, expr) = match *kind {
                    "guard" => (&mut guard, format!("typeof x === \"{t}\"")),
                    "discriminant" => (&mut discriminant, t.to_string()),
                    _ => (&mut condition, t.to_string()),
                };
                let i = matrix.push(s, t)?;
                matrix
                    .lines
                    .push(format!("function f{i}(x: {s}) {{ if ({expr}) {{"));
                for (branch, result) in [yes, no].iter().enumerate() {
                    if branch > 0 {
                        matrix.lines.push("} else {".into());
                    }
                    matrix.lines.push(format!("const upper: {result} = x;"));
                    matrix
                        .lines
                        .push(format!("const lower: typeof x = value<{result}>();"));
                }
                matrix.lines.push("} }".into());
            }
            _ => return Err(format!("unknown prediction: {line}").into()),
        }
    }
    let ranks: BTreeSet<_> = numbers.iter().map(|&(x, _)| x).collect();
    if ranks.len() != 45
        || ranks != unary
        || numbers.len() != ranks.len().pow(2)
        || numbers.iter().any(|(_, y)| !ranks.contains(y))
    {
        return Err("incomplete binary64 matrix".into());
    }
    println!(
        "binary64: {} arithmetic results and {} unary checks agree with Rust f64",
        numbers.len() * 7,
        unary.len() * 8
    );
    let types: BTreeSet<_> = inter.pairs.iter().map(|(s, _)| *s).collect();
    let shapes: BTreeSet<_> = structural.pairs.iter().map(|(s, _)| *s).collect();
    let mut all = types.clone();
    all.extend(["any", "unknown"]);
    let guards = BTreeSet::from([
        "string",
        "number",
        "bigint",
        "boolean",
        "symbol",
        "object",
        "undefined",
        "function",
    ]);
    let conditions: BTreeSet<_> = condition.pairs.iter().map(|(_, t)| *t).collect();
    if types.len() != 128
        || all.len() != 130
        || !types.contains("never")
        || !assign.complete(&all, &all)
        || shapes.len() != 88
        || !structural.complete(&shapes, &shapes)
        || !record_meet.complete(&shapes, &shapes)
        || !record_union.dimensions(8, 64)
        || !flags.dimensions(8, 64)
        || !discriminant.dimensions(64, 16)
        || !inter.complete(&types, &types)
        || !guard.complete(&types, &guards)
        || conditions.len() != 14
        || !condition.complete(&types, &conditions)
    {
        return Err("incomplete prediction matrix".into());
    }
    if !full {
        return Ok(ExitCode::SUCCESS);
    }
    let reference = ROOT.join("target/typescript7/bin/tsc");
    crate::harness::check_all(&work, &proofs, &reference, jobs)?;
    check_project_versions(&work, &proofs, &reference)?;
    check_comparisons(&work, &proofs, &reference)?;
    for (name, matrix) in [
        ("structural", structural),
        ("recordMeet", record_meet),
        ("discriminant", discriminant),
        ("recordUnion", record_union),
        ("flags", flags),
        ("assign", assign),
        ("inter", inter),
        ("guard", guard),
        ("condition", condition),
    ] {
        let path = work.join(format!("{name}.ts"));
        fs::write(&path, matrix.lines.join("\n") + "\n")?;
        let records = matches!(name, "structural" | "recordMeet" | "recordUnion" | "flags");
        if matrix.check(&compiler(), &path, records)? != matrix.check(&reference, &path, records)? {
            return Err(format!("diagnostic text differs: {name}").into());
        }
        println!(
            "{name}: {} cases, {} expected errors, both compilers agree",
            matrix.pairs.len(),
            matrix.errors.len()
        );
    }
    Ok(ExitCode::SUCCESS)
}
