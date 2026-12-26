use super::{cases::Observed, lean_time, profile, syntax, Options, Sample, Stage, Suite};
use crate::Result;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use tsc_syntax::SyntaxKind;

pub(super) const SCHEMA: u32 = 1;

#[derive(Default)]
pub(super) struct DomainCounts {
    pub checked: usize,
    pub empty: usize,
}

impl DomainCounts {
    pub fn include(&mut self, flags: Option<&[bool]>) {
        if let Some(domains) = flags {
            self.checked += domains.len();
            self.empty += domains.iter().filter(|&&present| !present).count();
        }
    }
}

#[derive(Default)]
pub(super) struct Totals {
    pub proved: usize,
    type_instances: usize,
    domains: DomainCounts,
    predicates: DomainCounts,
    normal: DomainCounts,
    pub refuted: usize,
    pub quality: usize,
    pub ambiguous: usize,
    pub partial: usize,
    unknown: usize,
    matched: usize,
    unsupported: usize,
    syntax_rejections: usize,
    differences: usize,
}

impl Totals {
    pub fn include(&mut self, obs: &Observed) {
        self.proved += obs.proved;
        self.domains.include(obs.generic_inputs.as_deref());
        self.predicates.include(obs.predicate_inputs.as_deref());
        self.normal.include(obs.normal_returns.as_deref());
        self.type_instances += obs.type_instances.iter().flatten().sum::<usize>();
        self.refuted += obs.refuted;
        self.unknown += obs.unknown;
        self.matched += obs.matched_js;
        self.unsupported += obs.unsupported_js;
        self.syntax_rejections += obs.rejected_js;
        self.differences += obs.node_differences.len();
        if let Some((a, p)) = obs.quality {
            self.quality += obs.proved;
            self.ambiguous += a;
            self.partial += p;
        }
    }
}

#[cfg(unix)]
pub(super) fn memory() -> Value {
    use nix::sys::resource::{getrusage, UsageWho};
    fn peak(who: UsageWho) -> Option<u64> {
        let rss = u64::try_from(getrusage(who).ok()?.max_rss()).ok()?;
        if rss == 0 {
            return None;
        }
        // Darwin reports bytes. Linux and the BSDs use KiB.
        if cfg!(target_vendor = "apple") {
            Some(rss)
        } else {
            rss.checked_mul(1024)
        }
    }
    json!({"self_rss_bytes":peak(UsageWho::RUSAGE_SELF),
           "child_rss_bytes":peak(UsageWho::RUSAGE_CHILDREN)})
}

#[cfg(not(unix))]
pub(super) fn memory() -> Value {
    Value::Null
}

pub(super) fn throughput(count: usize, micros: u64) -> Option<f64> {
    (micros > 0 && count > 0).then(|| 60_000_000.0 * count as f64 / micros as f64)
}

pub(super) fn timing(mut samples: Vec<u64>) -> Value {
    if samples.is_empty() {
        return Value::Null;
    }
    samples.sort_unstable();
    let n = samples.len();
    // Nearest rank. Keep integer units, including for very short cases.
    let at = |percent: usize| samples[(n * percent).div_ceil(100) - 1];
    let total = samples.iter().sum::<u64>();
    json!({"n":n,"sum_us":total,"p50_us":at(50),"p95_us":at(95),"p99_us":at(99),
        "max_us":samples[n-1],"cases_per_minute":if total>0{Some(60_000_000.0*n as f64/total as f64)}else{None}})
}

// AST presence in a verified fixture is evidence for that concrete file
// only. Do not ascribe coverage of a feature's semantics to a keyword.
fn inventory(rows: &[Sample<'_>]) -> Value {
    let mut hits = BTreeMap::<SyntaxKind, BTreeMap<&str, usize>>::new();
    for s in rows
        .iter()
        .filter(|r| r.iteration == 1 && r.row.error.is_none())
    {
        let r = &s.row;
        for k in &r.seen.ast {
            let entry = hits.entry(*k).or_default();
            *entry.entry("ast").or_default() += 1;
            *entry.entry(r.result.status).or_default() += 1;
        }
        for k in &r.seen.lexed {
            *hits.entry(*k).or_default().entry("scanner").or_default() += 1;
        }
    }
    let mut ast = 0;
    let mut any = 0;
    let mut proof = 0;
    let mut operational = 0;
    let mut negative = 0;
    let mut groups = BTreeMap::<&str, BTreeMap<&str, usize>>::new();
    let mut outside = Vec::new();
    let mut scanner_only = Vec::new();
    let mut kinds = BTreeMap::new();
    let mut missing = Vec::new();
    for k in syntax::inventory() {
        let hit = hits.entry(k).or_default();
        ast += usize::from(hit.contains_key("ast"));
        any += usize::from(!hit.is_empty());
        let group = syntax::group(k);
        let name = format!("{k:?}");
        let group_counts = groups.entry(group).or_default();
        for (key, seen) in [
            ("total", true),
            ("ast", hit.contains_key("ast")),
            ("ast_or_scanner", !hit.is_empty()),
            ("proved", hit.contains_key("proved")),
            ("operational", hit.contains_key("operational")),
            ("refuted", hit.contains_key("refuted")),
        ] {
            *group_counts.entry(key).or_default() += usize::from(seen);
        }
        proof += usize::from(hit.contains_key("proved"));
        negative += usize::from(hit.contains_key("refuted"));
        operational += usize::from(hit.contains_key("operational"));
        if hit.contains_key("ast")
            && !hit.contains_key("proved")
            && !hit.contains_key("operational")
        {
            outside.push(name.clone());
        }
        if hit.contains_key("scanner") && !hit.contains_key("ast") {
            scanner_only.push(name.clone());
        }
        if hit.is_empty() {
            missing.push(name.clone());
        }
        kinds.insert(name, json!({"index":k.value(),"group":group,"files":hit}));
    }
    json!({"total":kinds.len(),"ast":ast,"ast_or_scanner":any,
        "in_proved_cases":proof,"in_operational_cases":operational,"in_refuted_cases":negative,
        "outside_positive_cases":outside,"scanner_only":scanner_only,
        "unobserved":missing,"groups":groups,"kinds":kinds})
}

fn cases_json(rows: &[Sample<'_>]) -> Vec<Value> {
    rows.iter()
        .map(|s| {
            let r = &s.row;
            let mut json = r.result.json();
            json["case"] = json!(&s.case.id);
            json["path"] = json!(&s.case.path);
            json["suite"] = json!(s.case.suite.label());
            json["iteration"] = json!(s.iteration);
            json["elapsed_us"] = json!(r.elapsed_us);
            json["lean"] = r.lean.json();
            json["input_hash"] = json!(&r.fingerprint);
            json["error"] = json!(&r.error);
            if r.error.is_some() {
                json["last_observation"] = json!(r.result.status);
                json["outcome"] = json!(if r.result.unknown > 0 {
                    "unknown"
                } else {
                    "error"
                });
            }
            json["nodes"] = json!(r.seen.nodes);
            if s.iteration == 1 && !r.seen.ast.is_empty() {
                json["ast"] = json!(r
                    .seen
                    .ast
                    .iter()
                    .map(|k| format!("{k:?}"))
                    .collect::<Vec<_>>());
            }
            json
        })
        .collect()
}

fn compare(current: &Value, base: &Value) -> Result<Vec<String>> {
    if base["ok"] != true
        || base["schema"] != current["schema"]
        || base["cohort"] != current["cohort"]
    {
        return Err("baseline must be a passing run with matching cases, inputs, lane, build, toolchain and repeats".into());
    }
    let throughput = if current["cohort"]["jobs"].as_u64().unwrap_or(1) > 1 {
        "/performance/batch_cases_per_minute"
    } else {
        "/performance/elapsed/cases_per_minute"
    };
    let mut flags = Vec::new();
    for (path, percent) in [
        ("/performance/elapsed/p95_us", 115.0),
        (throughput, 90.0),
        ("/performance/cold_build_us", 115.0),
        ("/performance/memory/child_rss_bytes", 115.0),
    ] {
        let get = |r: &Value| r.pointer(path).and_then(Value::as_f64).filter(|v| *v > 0.);
        match (get(base), get(current)) {
            (Some(old), Some(new)) => {
                let ratio = new * 100.0 / old;
                if (percent > 100.0 && ratio >= percent) || (percent < 100.0 && ratio <= percent) {
                    flags.push(format!(
                        "{path} {old:.2} -> {new:.2} ({ratio:.1}% of baseline)"
                    ));
                }
            }
            (None, None) if !path.contains("/elapsed/") && path != throughput => {}
            _ => return Err(format!("incomplete performance metric {path}").into()),
        }
    }
    Ok(flags)
}

pub(super) fn build(
    opts: &Options,
    rows: &[Sample<'_>],
    cold: Option<u64>,
    elapsed: u64,
    baseline: Option<&Value>,
) -> Result<Value> {
    let mut totals = Totals::default();
    let mut failed = 0;
    let mut strict_failures = 0;
    let mut outcomes = BTreeMap::<&str, usize>::new();
    let mut evidence = BTreeMap::<&str, usize>::new();
    let mut cohort = BTreeMap::new();
    let mut changed = BTreeSet::new();
    let mut scheduled = 0;
    let mut changed_results = BTreeSet::new();
    let mut first_results = BTreeMap::new();
    for s in rows {
        let r = &s.row;
        let id = &s.case.id;
        if opts.stage == Stage::Verify && s.iteration == 1 {
            scheduled += s.case.suite.contracts();
        }
        let fingerprint = (&r.fingerprint, s.case.suite.label());
        if cohort
            .insert(id, fingerprint)
            .is_some_and(|other| other != fingerprint)
        {
            changed.insert(id);
        }
        if r.error.is_some() {
            if s.iteration == 1 {
                totals.unknown += r.result.unknown;
            }
            failed += 1;
            continue;
        }
        // Compare observations, including counterexamples, without timing data.
        if opts.repeat > 1 {
            let result = &r.result;
            let observed = (
                result.status,
                result.proved,
                result.refuted,
                result.unknown,
                result.quality,
                result.evidence,
                (
                    &result.type_instances,
                    &result.generic_inputs,
                    &result.predicate_inputs,
                    &result.normal_returns,
                ),
                &result.detail,
                result.matched_js,
                result.unsupported_js,
                result.rejected_js,
                &result.node_differences,
            );
            if first_results
                .insert(id, observed)
                .is_some_and(|old| old != observed)
            {
                changed_results.insert(id);
            }
        }
        if opts.strict && !r.result.node_differences.is_empty() {
            strict_failures += 1;
        }
        // Repetition must not inflate coverage or the number of proofs.
        if s.iteration != 1 {
            continue;
        }
        totals.include(&r.result);
        *outcomes.entry(r.result.status).or_default() += 1;
        if let Some(e) = r.result.evidence {
            *evidence.entry(e).or_default() += 1;
        }
    }
    let timed: Vec<_> = rows
        .iter()
        .filter(|s| match opts.stage {
            Stage::Verify => s.case.suite.uses_lean(),
            Stage::Types => !matches!(s.case.suite, Suite::Probe),
            Stage::Syntax | Stage::Node => true,
        })
        .map(|s| &s.row)
        .collect();
    // Count each successful check in throughput, and each distinct claim in
    // coverage. A failed case, a parser fixture or an unknown has no credit.
    let checked = rows
        .iter()
        .filter(|s| s.row.error.is_none())
        .map(|s| s.row.result.proved + s.row.result.refuted)
        .sum::<usize>();
    let total_us = elapsed.saturating_add(cold.unwrap_or(0));
    let cases = cases_json(rows);
    let perf = json!({
        "slowest_cases":profile::slowest(&cases)?,
        "checked_claims":checked, "elapsed_us":total_us,
        "checked_claims_per_minute":throughput(checked, elapsed),
        "cold_checked_claims_per_minute":throughput(checked, total_us),
        "lean":lean_time::summary(timed.iter().map(|r| r.lean)),
        "cold_build_us":cold,"batch_us":elapsed,
        "workers":opts.jobs.min(cohort.len()),
        "batch_cases_per_minute":if elapsed>0 {Some(rows.len() as f64*60_000_000.0/elapsed as f64)}else{None},
        "elapsed":timing(timed.iter().map(|r|r.elapsed_us).collect()),
        "rust_script_parse":timing(timed.iter().filter_map(|r|r.result.script_us.map(|t|t.0)).collect()),
        "reference_script_parse":timing(timed.iter().filter_map(|r|r.result.script_us.map(|t|t.1)).collect()),
        "rust_typecheck":timing(timed.iter().filter_map(|r|r.result.rust_us).collect()),
        "reference_typecheck":timing(timed.iter().filter_map(|r|r.result.reference_us).collect()),
        "verify":timing(timed.iter().filter_map(|r|r.result.verify_us).collect()),
        "memory":memory()
    });
    let claims = totals.proved + totals.refuted + totals.unknown;
    let mut report = json!({
        "schema":SCHEMA,
        "cohort":{"lane":format!("{:?}",opts.stage),"inputs":cohort,"repeat":opts.repeat,
            "platform":std::env::consts::OS,"arch":std::env::consts::ARCH,
            "debug_assertions":cfg!(debug_assertions),
            "logical_cpus":std::thread::available_parallelism().ok().map(usize::from),
            "lean":include_str!("../../../../proofs/lean-toolchain").trim(),
            "lean_threads":crate::LEAN_THREADS},
        "ok":failed==0 && strict_failures==0 && changed.is_empty() && changed_results.is_empty()
            && totals.unknown==0 && scheduled==claims,
        "changed_results":changed_results,
        "failures":failed+strict_failures,"strict_failures":strict_failures,"changed_inputs":changed,
        "coverage":{"cases":outcomes, "type_instances":totals.type_instances,
            "generic_domains":totals.domains.checked,"empty_generic_domains":totals.domains.empty,
            "predicate_domains":totals.predicates.checked,"empty_predicate_domains":totals.predicates.empty,
            "normal_return_checks":totals.normal.checked,"no_normal_returns":totals.normal.empty,
            "evidence":evidence,"proved":totals.proved,"refuted":totals.refuted,
            "unknown":totals.unknown,"claims":claims,"expected_claims":scheduled,
            "unaccounted":scheduled.saturating_sub(claims),
            "quality_checked":totals.quality,"unique":totals.quality-totals.ambiguous,"total":totals.quality-totals.partial,
            "ambiguous":totals.ambiguous,"partial":totals.partial,
            "node_syntax_rejections":totals.syntax_rejections,"node_matches":totals.matched,"node_unsupported":totals.unsupported,"node_differences":totals.differences},
        "syntax":if opts.stage==Stage::Node{Value::Null}else{inventory(rows)},
        "performance":perf,"cases":cases
    });
    if opts.jobs != 1 {
        report["cohort"]["jobs"] = json!(opts.jobs);
    }
    if opts.stage == Stage::Node {
        report["cohort"]["strict"] = json!(opts.strict);
        let versions = rows
            .iter()
            .filter_map(|s| s.row.result.node_version.as_deref())
            .collect::<BTreeSet<_>>();
        if versions.len() > 1 {
            return Err("Node version changed within batch".into());
        }
        report["cohort"]["node"] = json!(versions.first());
    }
    if let Some(base) = baseline {
        if report["ok"] == true {
            let mut flags = compare(&report, base)?;
            let comparison = profile::comparison(&report, base, &mut flags)?;
            report["comparison"] = comparison;
            report["ok"] = json!(flags.is_empty());
            report["regressions"] = json!(flags);
        }
    }
    Ok(report)
}

pub(super) fn print(r: &Value) {
    let s = &r["syntax"];
    if !s.is_null() {
        println!(
            "Syntax kinds: {} in the AST, {} with the scanner, {} total",
            s["ast"], s["ast_or_scanner"], s["total"]
        );
        println!("Unobserved: {}", s["unobserved"]);
    }
    println!("Coverage: {}", r["coverage"]);
    println!("Performance: {}", r["performance"]);
    if !r["regressions"].is_null() {
        println!("Regressions: {}", r["regressions"]);
        for label in ["slower", "faster"] {
            if let Some(entries) = r["comparison"][label].as_array() {
                for item in entries {
                    println!(
                        "{} {} by {:+.3} s at p50",
                        item["case"],
                        label,
                        item["delta_us"].as_f64().unwrap_or_default() / 1e6
                    );
                }
            }
        }
    }
    println!(
        "Failures: {}. Changed inputs: {}. Changed results: {}. Passed: {}",
        r["failures"], r["changed_inputs"], r["changed_results"], r["ok"]
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nearest_rank_and_rejection_of_mismatched_baselines() {
        assert!(timing(vec![]).is_null());
        let times = timing((1..=100).rev().collect());
        assert_eq!(times["p50_us"], 50);
        assert_eq!(times["p95_us"], 95);
        assert_eq!(times["p99_us"], 99);
        assert_eq!(times["sum_us"], 5050);
        let base = json!({"schema":1,"ok":true,"cohort":{"lane":"Verify"},
            "performance":{"elapsed":{"p95_us":100,"cases_per_minute":100},"cold_build_us":100,"memory":{"child_rss_bytes":100}}});
        let mut current = base.clone();
        current["performance"]["elapsed"] = json!({"p95_us":114,"cases_per_minute":91});
        assert!(compare(&current, &base).unwrap().is_empty());
        current["performance"]["elapsed"] = json!({"p95_us":115,"cases_per_minute":90});
        current["performance"]["cold_build_us"] = json!(116);
        current["performance"]["memory"]["child_rss_bytes"] = json!(200);
        assert_eq!(compare(&current, &base).unwrap().len(), 4);
        current["cohort"]["lane"] = json!("Types");
        assert!(compare(&current, &base).is_err());
        assert!(compare(&base, &json!({})).is_err());
        assert!(compare(
            &base,
            &json!({"schema":1,"ok":false,"cohort":base["cohort"]})
        )
        .is_err());
    }
}
