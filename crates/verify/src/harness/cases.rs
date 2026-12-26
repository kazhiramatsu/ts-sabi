use super::catalog::{self, Expected};
use super::{witnesses, Case, Goal, Stage, Suite};
use crate::{compiler, javascript, program, project::Project, proof, typecheck, verdict, Result};
use serde_json::{json, Value};
use std::{fs, path::Path, process::Command, time::Instant};

// Affected engines try the middle of a surrogate pair in Unicode mode.
// The non-word-boundary and lastIndex suites check different observations.
fn boundary_differences() -> Vec<Value> {
    let mut rows = Vec::new();
    for (label, count, lean, node) in [
        ("check", 3, "false true false", "true true true"),
        ("sticky", 4, "false 0 true", "true 2 true"),
        ("multi", 4, "false 0 true", "true 2 true"),
    ] {
        for i in 0..count {
            let name = format!("{label}-{i}");
            rows.push(json!({"name":name,"lean":format!("{name} {lean}"),"node":format!("{name} {node}")}));
        }
    }
    for (i, expected, observed) in [(0, 4, 2), (1, 4, 2), (2, 4, 2), (3, 3, 2), (7, 2, 1)] {
        let name = format!("ahead-{i}");
        rows.push(json!({
            "name": name,
            "lean": format!("{name} true {expected} true"),
            "node": format!("{name} true {observed} true")
        }));
    }
    rows
}

// A throwing return getter changes the observed number of pending
// microtasks on affected engines. Pin both the input and the trace, so
// an extra pull, a different exception or a different tick is a failure.
fn array_close_differences() -> Vec<Value> {
    const LOW: &str = "-340282366920938463463374607431768211457";
    let inputs = [
        (0, 1, LOW, 1),
        (0, 2, LOW, 1),
        (0, 2, "0", 1),
        (0, 3, LOW, 1),
        (0, 3, "0", 2),
        (0, 4, LOW, 1),
        (0, 4, "0", 1),
        (0, 4, "5", 3),
        (0, 5, LOW, 1),
        (0, 6, LOW, 2),
        (0, 6, "0", 3),
        (0, 6, "5", 3),
        (0, 7, LOW, 1),
        (0, 7, "0", 5),
        (0, 7, "5", 9),
        (1, 4, "0", 3),
        (1, 5, "0", 4),
        (1, 6, "0", 1),
        (1, 7, "0", 8),
        (2, 2, "0", 1),
        (2, 3, "0", 2),
        (2, 4, "0", 1),
        (2, 6, "0", 3),
        (2, 7, "0", 5),
    ];
    inputs
        .into_iter()
        .map(|(i, j, c, pulls)| {
            let name = format!("program-{i}-sample-{j}-capture-{c}-getThrows");
            let mut prefix = String::new();
            for k in 1..=pulls {
                let tick = format!("P:A{}|", "N".repeat(k));
                prefix.push_str(&tick.repeat(2));
            }
            let close = format!("A{}G", "N".repeat(pulls));
            let lean = format!(
                "{name} throw(22) - {} {prefix}P:{close}|S:{close}",
                pulls * 2 + 1
            );
            let node = format!("{name} throw(22) - {} {prefix}S:{close}", pulls * 2);
            json!({"name":name,"lean":lean,"node":node})
        })
        .collect()
}

#[derive(Default, Debug)]
pub(super) struct Observed {
    pub status: &'static str,
    pub proved: usize,
    pub refuted: usize,
    pub unknown: usize,
    pub quality: Option<(usize, usize)>,
    pub detail: Vec<String>,
    pub matched_js: usize,
    pub unsupported_js: usize,
    pub rejected_js: usize,
    pub node_differences: Vec<Value>,
    pub node_version: Option<String>,
    pub type_instances: Option<Vec<usize>>,
    pub generic_inputs: Option<Vec<bool>>,
    pub predicate_inputs: Option<Vec<bool>>,
    pub normal_returns: Option<Vec<bool>>,
    pub script_us: Option<(u64, u64)>,
    pub rust_us: Option<u64>,
    pub reference_us: Option<u64>,
    pub verify_us: Option<u64>,
    pub evidence: Option<&'static str>,
}

impl Observed {
    pub fn json(&self) -> Value {
        json!({
            "type_instances":self.type_instances,
            "generic_inputs":self.generic_inputs,
            "predicate_inputs":self.predicate_inputs,"normal_returns":self.normal_returns,
            "outcome": self.status, "evidence": self.evidence, "proved":self.proved,
            "refuted":self.refuted, "unknown":self.unknown,
            "ambiguous":self.quality.map(|(a,_)|a), "partial":self.quality.map(|(_,p)|p),
            "node_differences":self.node_differences,
            "notes":self.detail, "node_syntax_rejections":self.rejected_js, "node_matches":self.matched_js, "node_unsupported":self.unsupported_js,
            "rust_typecheck_us":self.rust_us, "reference_typecheck_us":self.reference_us,
            "rust_script_parse_us":self.script_us.map(|t|t.0),
            "reference_script_parse_us":self.script_us.map(|t|t.1),
            "verify_us":self.verify_us
        })
    }

    fn counts(&mut self, total: usize, bad: usize, missing: usize) -> Result<()> {
        self.proved = total
            .checked_sub(bad)
            .and_then(|n| n.checked_sub(missing))
            .ok_or("inconsistent verification counts")?;
        self.refuted = bad;
        self.unknown = missing;
        self.status = if missing > 0 {
            "unknown"
        } else if bad > 0 {
            "refuted"
        } else {
            "proved"
        };
        Ok(())
    }

    fn audit(
        &mut self,
        name: &str,
        expected: Expected,
        size: usize,
        actual: usize,
        report: &proof::Report,
    ) -> Result<()> {
        self.counts(actual, report.failures, report.unknown)?;
        self.detail.clone_from(&report.messages);
        let failures = match expected {
            Expected::Specifications(_, _) => 0,
            Expected::Violations(n) => n,
        };
        if actual != size
            || report.failures != failures
            || report.unknown != 0
            || !report.translated.is_empty()
        {
            return Err(format!("{name}: expected {size} direct claims with {failures} violations, got {actual} claims, {} violations, {} unknown, {} translated",
                report.failures,report.unknown, report.translated.len()).into());
        }
        if let Expected::Specifications(ambiguous, faults) = expected {
            if report.uniqueness
                != Some(proof::Summary {
                    refuted: ambiguous,
                    unknown: 0,
                })
                || report.totality
                    != Some(proof::Summary {
                        refuted: faults,
                        unknown: 0,
                    })
            {
                return Err(format!(
                    "unexpected specification results in {name}: {:?} {:?}",
                    report.uniqueness, report.totality
                )
                .into());
            }
            self.quality = Some((ambiguous, faults));
        }
        Ok(())
    }

    fn contracts(
        &mut self,
        run: &Run<'_>,
        name: &str,
        source: &str,
        size: usize,
        expected: Expected,
    ) -> Result<()> {
        let program = program::translate(source)?;
        let runtime = catalog::runtime(name);
        let report = proof::check_fixture(
            run.work,
            &program,
            source,
            expected.mode(),
            if catalog::pure_text(name) {
                javascript::Runtime::PureText
            } else if catalog::pure(name) {
                javascript::Runtime::Pure
            } else if runtime {
                javascript::Runtime::Ecma
            } else {
                javascript::Runtime::Off
            },
            run.model,
        )?;
        self.audit(name, expected, size, program.claims.len(), &report)?;
        witnesses::check(name, expected, runtime, &report)?;
        self.evidence = Some(if catalog::pure_text(name) {
            "pure-text-js"
        } else if catalog::pure(name) {
            "pure-js"
        } else if runtime {
            "independent-js"
        } else {
            "source-and-emission"
        });
        if run.verbose && verdict(&program, report) != expected.exit_code() {
            return Err(format!("unexpected outcome: {name}").into());
        }
        Ok(())
    }

    fn effects(
        &mut self,
        work: &Path,
        source: &str,
        heap: bool,
        count: usize,
        bad: usize,
        format: proof::Model,
    ) -> Result<()> {
        let report = if heap {
            let (js, implementation) = javascript::emit_heap(work, source)?;
            proof::effects::heap::verify(work, source, &js, implementation, format)?
        } else {
            let (js, surface) = javascript::emit_stateful(work, source)?;
            proof::effects::verify(work, source, &js, &surface, format)?
        };
        self.counts(report.messages.len(), report.failures, 0)?;
        self.detail = report.messages;
        let goal = match (heap, bad) {
            (false, 0) => "state_clients",
            (false, _) => "state_refuted",
            (true, 0) => "heap_properties",
            (true, _) => "heap_refuted",
        };
        if self.detail.len() != count
            || report.failures != bad
            || !report
                .certificate
                .contains(&format!("#print axioms {goal}\n"))
        {
            return Err(format!(
                "expected {count} stateful claims, {bad} violations, and audited {goal}"
            )
            .into());
        }
        self.evidence = Some(if heap { "heap" } else { "state" });
        Ok(())
    }

    fn project(
        &mut self,
        run: &Run<'_>,
        input: &Project,
        goal: super::catalog::ProjectGoal,
    ) -> Result<()> {
        let good = goal.violation.is_none();
        let program = input.translate()?;
        let expected = if good {
            Expected::Specifications(0, 0)
        } else {
            Expected::Violations(1)
        };
        let report = proof::check_project(
            run.work,
            &program,
            input,
            expected.mode(),
            if catalog::pure_project(&input.entry) {
                javascript::Runtime::Pure
            } else {
                javascript::Runtime::Ecma
            },
            run.model,
        )?;
        self.audit(
            &input.entry,
            expected,
            goal.claims,
            program.claims.len(),
            &report,
        )?;
        if input.modules.len() != goal.modules {
            return Err("unexpected project size".into());
        }
        let goals = if good {
            ["emitted_decision", "runtime_decision"]
        } else {
            ["emitted_refuted", "runtime_refuted"]
        };
        if goals.iter().any(|goal| {
            !report
                .certificate
                .contains(&format!("#print axioms {goal}\n"))
        }) {
            return Err("incomplete project emission checks".into());
        }
        if let Some(witness) = goal.violation {
            if !report.messages.iter().any(|m| m == witness) {
                return Err(format!("missing project counterexample for {}", goal.name).into());
            }
        }
        self.evidence = Some(if catalog::pure_project(&input.entry) {
            witnesses::pure(&input.entry, expected, &report)?;
            if !program.recursive.is_empty()
                && ["clients", "client_pure", "eventually"].iter().any(|name| {
                    !report
                        .certificate
                        .contains(&format!("#print axioms runtime_{name}\n"))
                })
            {
                return Err("incomplete recursive project client proofs".into());
            }
            "pure-js"
        } else {
            "project-independent-js"
        });
        if run.verbose && verdict(&program, report) != expected.exit_code() {
            return Err("unexpected project verdict".into());
        }
        Ok(())
    }

    fn refuse(&mut self, source: &str, reason: &str) -> Result<()> {
        match program::translate(source) {
            Ok(_) => Err("pure translator unexpectedly accepted the unsupported case. Check its semantics before promoting it".into()),
            Err(err) if err==reason => {
                self.status="unsupported";
                self.detail.push(err);
                Ok(())
            }
            Err(err) => Err(format!("expected rejection {reason:?}, found {err:?}").into()),
        }
    }

    // An engine may fix one or more of these discrepancies independently.
    // Retain both full traces and check every difference against the fixed rows.
    fn engine_comparison(&mut self, lane: &str, expected: usize, output: &str) -> Result<()> {
        let data: Value = serde_json::from_str(output)?;
        let array = |k: &str| data[k].as_array().ok_or("missing observation rows");
        let known = array("known")?;
        let differences = array("differences")?;
        let pinned = match lane {
            "async-array-find" => array_close_differences(),
            "regexp-boundary" => boundary_differences(),
            _ => Vec::new(),
        };
        let mut allowed = match lane {
            "for-await" => [
                "sync-nextError",
                "sync-nextPrimitive",
                "sync-empty-valueError",
                "sync-throw-returnGetter",
            ]
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>(),
            "spread-order" => [
                "symbol-first",
                "symbol-first-throw",
                "symbol-first-delete",
                "symbol-first-both-throw",
            ]
            .into_iter()
            .collect(),
            _ if !pinned.is_empty() && known.iter().all(|row| pinned.contains(row)) => pinned
                .iter()
                .filter_map(|row| row["name"].as_str())
                .collect(),
            _ => return Err("no matching known differences for this lane".into()),
        };
        for row in known {
            let name = row["name"].as_str().ok_or("missing case name")?;
            if !allowed.remove(name)
                || row["lean"] == row["node"]
                || ["lean", "node"].iter().any(|k| {
                    !row[k]
                        .as_str()
                        .is_some_and(|s| s.starts_with(&format!("{name} ")))
                })
            {
                return Err("invalid known engine differences".into());
            }
        }
        let mut seen = std::collections::BTreeSet::new();
        if !allowed.is_empty()
            || !array("unexpected")?.is_empty()
            || data["total"] != expected
            || differences.len() > expected
            || data["matched"] != expected - differences.len()
            || differences
                .iter()
                .any(|row| !known.contains(row) || !seen.insert(row["name"].as_str()))
        {
            return Err(format!("unrecognized {lane} results: {output}").into());
        }
        self.node_version = Some(
            data["nodeVersion"]
                .as_str()
                .ok_or("missing engine version")?
                .into(),
        );
        self.matched_js = expected - differences.len();
        self.node_differences.clone_from(differences);
        self.status = if seen.is_empty() {
            "matched"
        } else {
            "known-difference"
        };
        self.evidence = Some("differential");
        self.detail.push(format!(
            "{} matched, {} known differences",
            self.matched_js,
            seen.len()
        ));
        Ok(())
    }

    fn lexical_comparison(
        &mut self,
        matched: usize,
        unsupported: usize,
        output: &str,
    ) -> Result<()> {
        const SYNTAX_ERRORS: usize = 850;
        let report: Value = serde_json::from_str(output)?;
        if report["total"] != matched + unsupported + SYNTAX_ERRORS
            || report["matched"] != matched
            || report["unsupported"] != unsupported
            || report["syntaxErrors"] != SYNTAX_ERRORS
        {
            return Err(format!("unexpected lexical results: {output}").into());
        }
        self.node_version = Some(
            report["nodeVersion"]
                .as_str()
                .ok_or("missing engine version")?
                .into(),
        );
        self.matched_js = matched;
        self.unsupported_js = unsupported;
        self.rejected_js = SYNTAX_ERRORS;
        self.detail.push(format!(
            "{matched} matched, {SYNTAX_ERRORS} syntax rejections, {unsupported} unsupported"
        ));
        self.evidence = Some("differential");
        self.status = "matched";
        Ok(())
    }

    fn node(
        &mut self,
        proofs: &Path,
        work: &Path,
        name: &str,
        matched: usize,
        unsupported: usize,
    ) -> Result<()> {
        // Only catalog entries name scripts. No user file, glob or supplied
        // Lean search path reaches the differential execution environment.
        let out = Command::new("node")
            .arg(proofs.join(format!("differential/{name}.mjs")))
            .current_dir(proofs)
            .env("LEAN_PATH", work)
            .env("TS_VERIFY_LEAN_BATCH", "1")
            .output()?;
        let success = out.status.success();
        let text = crate::output_text(out)?;
        if success && name == "lexical-edges" {
            return self.lexical_comparison(matched, unsupported, &text);
        }
        if success
            && matches!(
                name,
                "for-await" | "spread-order" | "async-array-find" | "regexp-boundary"
            )
        {
            return self.engine_comparison(name, matched, &text);
        }
        if !success
            || text.lines().count() != 1
            || !text.starts_with("Node ")
            || !text.contains(&format!(" and Lean agreed on {matched} "))
            || (name == "type-level"
                && !text.contains(&format!(", {unsupported} unsupported inputs ")))
            || (name == "check" && !text.ends_with(&format!("Unsupported cases: {unsupported}.\n")))
        {
            return Err(format!(
                "expected {matched} agreements, {unsupported} unsupported. {text}"
            )
            .into());
        }
        self.node_version = text.split_whitespace().nth(1).map(str::to_owned);
        self.detail.push(text.trim_end().to_owned());
        self.status = "matched";
        self.evidence = Some("differential");
        self.matched_js = matched;
        self.unsupported_js = unsupported;
        Ok(())
    }
}

pub(super) struct Run<'a> {
    pub work: &'a Path,
    pub proofs: &'a Path,
    pub reference: &'a Path,
    pub stage: Stage,
    pub verbose: bool,
    pub model: proof::Model,
}

pub(super) fn micros(at: Instant) -> u64 {
    at.elapsed().as_micros().try_into().unwrap_or(u64::MAX)
}

impl Run<'_> {
    pub fn check(&self, case: &Case, row: &mut super::Row) -> Result<()> {
        let obs = &mut row.result;
        if let Suite::Node(entry, matched, unsupported) = case.suite {
            let mut hash = xxhash_rust::xxh3::Xxh3::new();
            for path in [&case.path, &format!("differential/{entry}.lean")] {
                let data = fs::read(self.proofs.join(path))?;
                hash.update(&(data.len() as u64).to_le_bytes());
                hash.update(&data);
            }
            row.fingerprint = format!("{:016x}", hash.digest());
            return obs.node(self.proofs, self.work, &case.id, matched, unsupported);
        }
        let input = self.proofs.join(&case.path);
        let mut digest = xxhash_rust::xxh3::Xxh3::new();
        let mut include = |file: &str, text: &str| -> Result<()> {
            row.seen.include(file, text)?;
            digest.update(&(file.len() as u64).to_le_bytes());
            digest.update(file.as_bytes());
            digest.update(&(text.len() as u64).to_le_bytes());
            digest.update(text.as_bytes());
            Ok(())
        };
        let declaration = match case.suite {
            Suite::Operation(f, _) => f
                .declaration_path(Path::new(&case.path))
                .map(|path| -> Result<_> {
                    let decl =
                        proof::operations::Declaration::read(f, &input, &self.proofs.join(&path))?;
                    include(&path.to_string_lossy(), decl.text())?;
                    Ok(decl)
                })
                .transpose()?,
            _ => None,
        };
        let contracts = match case.suite {
            Suite::Operation(f, _) if f.contract_project() => {
                let input = crate::project::ContractProject::load(&input, f)?;
                for m in &input.modules {
                    include(&format!("{}.ts", m.name), &m.text)?;
                }
                Some(input)
            }
            _ => None,
        };
        let (project, source) = if contracts.is_some() {
            (None, String::new())
        } else if matches!(case.suite, Suite::Project(_)) {
            let input = Project::load(&input)?;
            for m in &input.modules {
                include(&m.name, &m.text)?;
            }
            (Some(input), String::new())
        } else {
            let text = fs::read_to_string(input)?;
            include(&case.path, &text)?;
            (None, text)
        };
        row.fingerprint = format!("{:016x}", digest.digest());
        obs.status = "parsed";
        if self.stage == Stage::Syntax || matches!(case.suite, Suite::Probe) {
            return Ok(());
        }
        let language = match case.suite {
            Suite::Operation(feature, _) => feature.language(),
            _ => crate::Language::Ts,
        };
        let snapshot = self.work.join(language.snapshot());
        if project.is_none() && contracts.is_none() {
            fs::write(&snapshot, &source)?;
        }
        let check = |binary: &Path| -> Result<Vec<String>> {
            if language == crate::Language::Js {
                javascript::parse_script(binary, &snapshot, &source)
            } else if let Some(input) = &contracts {
                input.check_with(self.work, binary)
            } else if let Some(input) = &project {
                input.check_with(self.work, binary)
            } else if let Suite::Operation(feature, _) = case.suite {
                if let Some(decl) = &declaration {
                    decl.check(binary, self.work, &source)
                } else if feature.type_only() {
                    return feature.check_types(binary, self.work, &source);
                } else {
                    crate::typecheck_for(binary, &snapshot, feature.target())
                }
            } else {
                typecheck(binary, &snapshot)
            }?;
            Ok(Vec::new())
        };
        let started = Instant::now();
        let rust = check(&compiler());
        let rust_us = micros(started);
        let started = Instant::now();
        let reference = check(self.reference);
        let reference_us = micros(started);
        let script = language == crate::Language::Js;
        if script {
            obs.script_us = Some((rust_us, reference_us));
        } else {
            obs.rust_us = Some(rust_us);
            obs.reference_us = Some(reference_us);
        }
        if rust.is_err() || reference.is_err() {
            return Err(format!(
                "compiler validation failed. tsc-rs: {rust:?}, reference: {reference:?}"
            )
            .into());
        }
        let rejected = rust?;
        if rejected != reference? {
            return Err("compiler disagreement on rejected variance declarations".into());
        }
        obs.status = if script {
            "script-parsed"
        } else if rejected.is_empty() {
            "typed"
        } else {
            "variance-rejected"
        };
        if self.stage == Stage::Types {
            return Ok(());
        }
        let started = Instant::now();
        let answer = match case.suite {
            Suite::Contract(n, expected) => obs.contracts(self, &case.id, &source, n, expected),
            Suite::Effect { heap, count, bad } => {
                obs.effects(self.work, &source, heap, count, bad, self.model)
            }
            Suite::Project(goal) => {
                obs.project(self, project.as_ref().ok_or("missing project")?, goal)
            }
            Suite::Operation(f, expected) => {
                let report = if f.type_only() {
                    let names = f.inspect(&source)?;
                    let report =
                        f.verify_types(self.work, &source, &names, &rejected, self.model)?;
                    if report.certificate.contains("def emittedText") {
                        return Err("type-only proof unexpectedly contains JS output".into());
                    }
                    report
                } else if let Some(input) = &contracts {
                    let outputs = input.emit(self.work)?;
                    let report = proof::operations::verify_contract_project(
                        self.work, input, &outputs, self.model,
                    )?;
                    let audited = |name: &str| {
                        report
                            .certificate
                            .contains(&format!("#print axioms {}_{name}\n", f.label()))
                    };
                    if !audited("direct")
                        || (0..input.names.len()).any(|i| !audited(&format!("original_{i}")))
                        || (f == super::Feature::NamespaceProject
                            && !["sources", "imports", "shared", "calls"]
                                .into_iter()
                                .all(audited))
                    {
                        return Err("missing project origin or direct execution proof".into());
                    }
                    report
                } else {
                    let (selected, name, js) = f.emit(self.work, &source, declaration.as_ref())?;
                    if selected != f {
                        return Err("fixture selected a different operational model".into());
                    }
                    let texts = proof::operations::Texts {
                        source: &source,
                        js: &js,
                        declaration: declaration.as_ref(),
                    };
                    f.verify(self.work, texts, name, self.model)?
                };
                if !report
                    .certificate
                    .contains(&format!("#print axioms {}_program\n", f.label()))
                {
                    return Err("missing operational proof audit".into());
                }
                if f == super::Feature::OverloadType
                    && !report
                        .certificate
                        .contains("#print axioms overload_type_inventory\n")
                {
                    return Err("missing source overload inventory".into());
                }
                if f == super::Feature::ImportTypes
                    && ["linked", "origin", "erased"].iter().any(|part| {
                        !report
                            .certificate
                            .contains(&format!("#print axioms {}_{part}\n", f.label()))
                    })
                {
                    return Err("missing import type resolution or erasure proof".into());
                }
                if matches!(
                    f,
                    super::Feature::Generic
                        | super::Feature::GenericPair
                        | super::Feature::GenericModule
                        | super::Feature::GenericCall
                ) && ["agrees", "typed", "pure", "link", "correct", "execution_0"]
                    .iter()
                    .any(|s| {
                        !report
                            .certificate
                            .contains(&format!("#print axioms {}_{s}\n", f.label()))
                    })
                {
                    return Err("missing generic execution proof".into());
                }
                // These fixtures use primitive witnesses. Require all original
                // positions, including successful declarations after a failure.
                if matches!(
                    f,
                    super::Feature::GenericCall | super::Feature::GenericModule
                ) {
                    if let Goal::Functions { count, violations } = expected {
                        let audited = |kind, i| {
                            report
                                .certificate
                                .contains(&format!("#print axioms {}_{kind}_{i}\n", f.label()))
                        };
                        if !(0..count).all(|i| audited("execution", i)) {
                            return Err("missing per-function execution proof".into());
                        }
                        if f == super::Feature::GenericCall
                            && violations
                                .iter()
                                .any(|&(i, _)| !audited("trace", i) || !audited("machine_trace", i))
                        {
                            return Err("missing call path for generic counterexample".into());
                        }
                    }
                }
                if f == super::Feature::GenericCallType {
                    if let Goal::Functions { violations, .. } = expected {
                        if violations.iter().any(|(i, _)| {
                            !report
                                .certificate
                                .contains(&format!("#print axioms {}_trace_{i}\n", f.label()))
                        }) {
                            return Err("missing source call trace".into());
                        }
                    }
                }
                if f == super::Feature::TypeLevel {
                    let expected =
                        catalog::type_instances(&case.id).ok_or("missing type coverage target")?;
                    if report.type_instances.as_deref() != Some(expected)
                        || !report
                            .certificate
                            .contains("#print axioms type_level_coverage\n")
                        || !report
                            .certificate
                            .contains("#print axioms type_level_instances\n")
                    {
                        return Err(format!("incorrect finite coverage for {}", case.id).into());
                    }
                }
                if f.generic() || f.predicate() {
                    let flags = if f.generic() {
                        &report.generic_inputs
                    } else {
                        &report.predicate_inputs
                    }
                    .as_deref()
                    .ok_or("missing input domains")?;
                    let expected_empty: &[usize] = match case.id.as_str() {
                        "generics/emptyDomain" => &[0, 1, 3],
                        "generics/emptyForward" => &[0, 1],
                        "objects/assertNeverInput" => &[0],
                        "guards/typeGuards" => &[10],
                        _ => &[],
                    };
                    let audited = |tag: &str| {
                        report
                            .certificate
                            .contains(&format!("#print axioms {}_{tag}\n", f.label()))
                    };
                    if flags.len() != report.messages.len()
                        || !audited("inputs")
                        || !flags.iter().enumerate().all(|(i, &present)| {
                            present != expected_empty.contains(&i)
                                && present
                                    != report.messages[i].contains("no input in the modeled domain")
                                && audited(&format!("input_{i}"))
                        })
                    {
                        return Err(format!("incorrect input domains for {}", case.id).into());
                    }
                    if f.assertions() {
                        let normal = report
                            .normal_returns
                            .as_deref()
                            .ok_or("missing normal return domains")?;
                        let no_normal: &[usize] = match case.id.as_str() {
                            "objects/assertNeverInput" => &[0],
                            "objects/assertAlwaysThrows" => &[1],
                            _ => &[],
                        };
                        if normal.len() != flags.len()
                            || !audited("normals")
                            || !normal.iter().enumerate().all(|(i, &returns)| {
                                returns != no_normal.contains(&i)
                                    && (!returns && flags[i])
                                        == report.messages[i].contains("no normal return")
                                    && audited(&format!("normal_{i}"))
                            })
                        {
                            return Err(format!("incorrect normal returns for {}", case.id).into());
                        }
                    }
                }
                obs.generic_inputs = report.generic_inputs;
                obs.predicate_inputs = report.predicate_inputs;
                obs.normal_returns = report.normal_returns;
                obs.type_instances = report.type_instances;
                obs.detail = report.messages;
                obs.evidence = Some(f.label());
                match expected {
                    Goal::Functions { count, violations }
                        if count == obs.detail.len()
                            && report.failures == violations.len()
                            && (0..count).all(|i| {
                                let expected = violations.iter().find(|(j, _)| *j == i);
                                let theorem = if let Some((_, witness)) = expected {
                                    if obs.detail[i] != *witness {
                                        return false;
                                    }
                                    "refuted"
                                } else {
                                    "proved"
                                };
                                report.certificate.contains(&format!(
                                    "#print axioms {}_{theorem}_{i}\n",
                                    f.label()
                                ))
                            }) =>
                    {
                        obs.counts(count, report.failures, 0)?
                    }
                    Goal::Semantics if report.failures == 0 => obs.status = "operational",
                    Goal::Proved if report.failures == 0 => obs.counts(1, 0, 0)?,
                    Goal::Refuted(witness)
                        if report.failures == 1
                            && obs.detail == [witness]
                            && ["witness", "output"].iter().all(|goal| {
                                report
                                    .certificate
                                    .contains(&format!("#print axioms {}_{goal}\n", f.label()))
                            }) =>
                    {
                        obs.counts(1, 1, 0)?
                    }
                    _ => {
                        return Err(
                            format!("unexpected {} result: {:?}", f.label(), obs.detail).into()
                        )
                    }
                }
                Ok(())
            }
            Suite::Unsupported(reason) => obs.refuse(&source, reason),
            Suite::Probe | Suite::Node(..) => unreachable!(),
        };
        obs.verify_us = Some(micros(started));
        answer
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn async_find_pins_the_entire_close_trace() {
        let known = array_close_differences();
        assert_eq!(known.len(), 24);
        let mut report = json!({"nodeVersion":"v0.0.0","total":528,"matched":527,
            "known":known,"differences":[known[3]],"unexpected":[]});
        let mut obs = Observed::default();
        obs.engine_comparison("async-array-find", 528, &report.to_string())
            .unwrap();
        assert_eq!(obs.matched_js, 527);
        assert_eq!(obs.node_differences, [known[3].clone()]);
        report["known"][3]["node"] = json!(
            "program-0-sample-3-capture--340282366920938463463374607431768211457-getThrows extra"
        );
        report["differences"][0] = report["known"][3].clone();
        assert!(obs
            .engine_comparison("async-array-find", 528, &report.to_string())
            .is_err());
    }

    #[test]
    fn known_engine_differences_require_unique_names_and_complete_observations() {
        let known = [
            "sync-nextError",
            "sync-nextPrimitive",
            "sync-empty-valueError",
            "sync-throw-returnGetter",
        ]
        .map(|name| json!({"name":name,"lean":format!("{name} a"),"node":format!("{name} b")}));
        let data = json!({"nodeVersion":"v0.0.0","total":53,"matched":52,"known":known,"differences":[known[2]],"unexpected":[]});
        let mut obs = Observed::default();
        obs.engine_comparison("for-await", 53, &data.to_string())
            .unwrap();
        assert!(obs
            .engine_comparison("spread-order", 53, &data.to_string())
            .is_err());
        assert!(obs
            .engine_comparison("other", 53, &data.to_string())
            .is_err());
        assert_eq!(obs.matched_js, 52);
        assert_eq!(obs.node_differences, [known[2].clone()]);
        assert_eq!(obs.status, "known-difference");
        let mut fixed = data.clone();
        fixed["matched"] = json!(53);
        fixed["differences"] = json!([]);
        obs.engine_comparison("for-await", 53, &fixed.to_string())
            .unwrap();
        assert_eq!(obs.status, "matched");
        assert!(obs.node_differences.is_empty());
        for (key, value) in [
            ("matched", json!(51)),
            ("total", json!(54)),
            ("known", json!([known[2]])),
            ("unexpected", json!([known[2]])),
            (
                "differences",
                json!([{"name":"sync-empty-valueError","lean":"a","node":"c"}]),
            ),
        ] {
            let mut invalid = data.clone();
            invalid[key] = value;
            assert!(obs
                .engine_comparison("for-await", 53, &invalid.to_string())
                .is_err());
        }
        let mut duplicate = data;
        duplicate["matched"] = json!(51);
        duplicate["differences"] = json!([known[2], known[2]]);
        assert!(obs
            .engine_comparison("for-await", 53, &duplicate.to_string())
            .is_err());
    }
}
