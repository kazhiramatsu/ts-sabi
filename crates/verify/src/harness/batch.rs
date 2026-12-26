//! Verify independent user inputs against their own contracts. In contrast to
//! the regression corpus there are no expected failures or trusted filenames.
use super::{lean_time, micros, ordered, report, worker_count, worker_dirs, Feature, Groups};
use crate::{
    javascript::{self, Runtime},
    program::{self, stateful, Program},
    project::Project,
    proof::{
        self, effects,
        operations::{Declaration, Texts},
        Model, Summary,
    },
    Mode, Result, USAGE,
};
use serde_json::{json, Value};
use std::{
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    process::ExitCode,
    time::Instant,
};

struct Options {
    paths: Vec<PathBuf>,
    jobs: usize,
    json: bool,
    project: bool,
    contract_project: Option<Feature>,
    type_level: bool,
    runtime: Runtime,
    mode: Mode,
}

impl Options {
    fn parse(mut args: &[OsString]) -> Result<Self> {
        let mut jobs = None;
        let mut contract_project = None;
        let mut type_level = false;
        let (mut json, mut project, mut runtime, mut unique, mut total) =
            (false, false, Runtime::Off, false, false);
        let mut paths = Vec::new();
        while let Some((arg, rest)) = args.split_first() {
            args = rest;
            match arg.to_str() {
                Some("--json") if !json => json = true,
                Some("--project") if !project => project = true,
                Some(flag @ ("--commonjs" | "--namespace")) if contract_project.is_none() => {
                    contract_project = Feature::project_flag(flag);
                }
                Some("--type-level") if !type_level => type_level = true,
                Some("--require-ecma") if !runtime.enabled() => runtime = Runtime::Ecma,
                Some("--pure") if !runtime.enabled() => runtime = Runtime::Pure,
                Some("--pure-text") if !runtime.enabled() => runtime = Runtime::PureText,
                Some("--require-unique") if !unique => unique = true,
                Some("--require-total-spec") if !total => total = true,
                Some("--jobs") if jobs.is_none() => {
                    let (n, rest) = args.split_first().ok_or("missing worker count")?;
                    jobs = Some(worker_count(n)?);
                    args = rest;
                }
                Some("--") => {
                    paths.extend(args.iter().map(PathBuf::from));
                    break;
                }
                Some(s) if s.starts_with('-') => return Err(USAGE.into()),
                _ => paths.push(PathBuf::from(arg)),
            }
        }
        if paths.is_empty() {
            return Err("expected at least one input file after --batch".into());
        }
        let mode = match (unique, total) {
            (true, true) => Mode::Exact,
            (true, false) => Mode::Unique,
            (false, true) => Mode::Total,
            _ => Mode::Source,
        };
        if type_level
            && (project || contract_project.is_some() || mode != Mode::Source || runtime.enabled())
        {
            return Err(
                "type-level checks accept individual TS files without JavaScript options".into(),
            );
        }
        if contract_project.is_some() && (!project || mode != Mode::Source || runtime.enabled()) {
            return Err("use --batch --project with --commonjs or --namespace and no direct-program options".into());
        }
        Ok(Self {
            type_level,
            contract_project,
            paths,
            jobs: jobs.unwrap_or(1),
            json,
            project,
            runtime,
            mode,
        })
    }
}

type Callback = (Feature, Vec<String>);

enum Input {
    Direct(String, Box<Program>, Option<Callback>),
    Project(Project, Box<Program>),
    Contracts(crate::project::ContractProject),
    State(String, stateful::Surface, usize),
    Heap(String, &'static str),
    Operation(String, Feature, Vec<String>, Option<Declaration>),
}

impl Input {
    // Retain this exact snapshot for emission and for both Lean readers. Never
    // run user JavaScript. The extension selects the language, then the
    // declarations and contracts determine which proof is appropriate.
    fn read(path: &Path, opts: &Options) -> Result<Self> {
        if opts.type_level {
            let source = crate::read_ts(path)?;
            let (feature, names) = Feature::type_contract(&source)?;
            return Ok(Self::Operation(source, feature, names, None));
        }
        if let Some(feature) = opts.contract_project {
            return Ok(Self::Contracts(crate::project::ContractProject::load(
                path, feature,
            )?));
        }
        if opts.project {
            let project = Project::load(path)?;
            let program = project.translate()?;
            return Ok(Self::Project(project, Box::new(program)));
        }
        let language = crate::Language::from_path(path)?;
        let source = language.read(path)?;
        if language == crate::Language::Js {
            if opts.mode != Mode::Source || opts.runtime.enabled() {
                return Err("direct TypeScript options do not apply to a script".into());
            }
            let names = Feature::With.inspect(&source)?;
            return Ok(Self::Operation(source, Feature::With, names, None));
        }
        if language == crate::Language::Tsx {
            if opts.mode != Mode::Source || opts.runtime.enabled() {
                return Err("requested proof requires a direct TypeScript program".into());
            }
            let (feature, exports) = Feature::Jsx.resolve(&source)?;
            return Ok(Self::Operation(source, feature, exports, None));
        }
        let file = program::parse_checked(&source)?;
        let reason = match program::translate_file(&file, &source) {
            Ok(program) => {
                let callback = if opts.mode == Mode::Source
                    && !opts.runtime.enabled()
                    && program.claims.len() == 1
                {
                    Feature::array_callback(&file)
                } else {
                    None
                };
                return Ok(Self::Direct(source, Box::new(program), callback));
            }
            Err(reason) => reason,
        };
        if opts.mode != Mode::Source || opts.runtime.enabled() {
            return Err(format!("requested proof requires a direct program: {reason}").into());
        }
        if let Ok(name) = stateful::inspect_heap_file(&file) {
            return Ok(Self::Heap(source, name));
        }
        let state = stateful::inspect_file(&file).ok();
        if state.as_ref().is_none_or(|s| s.cells.is_empty()) {
            if let Some((feature, exports)) = Feature::contract(&file) {
                let declaration = feature
                    .declaration_path(path)
                    .map(|decl| Declaration::read(feature, path, &decl))
                    .transpose()?;
                return Ok(Self::Operation(source, feature, exports, declaration));
            }
        }
        if let Some(surface) = state {
            let n = effects::contract_count(&surface)?;
            return Ok(Self::State(source, surface, n));
        }
        Err(reason.into())
    }

    fn describe(&self) -> (&'static str, usize) {
        match self {
            Self::Direct(_, p, _) => ("contract", p.claims.len()),
            Self::Project(_, p) => ("project", p.claims.len()),
            Self::Contracts(p) => (p.feature.label(), p.names.len()),
            Self::State(_, _, count) => ("state", *count),
            Self::Heap(..) => ("heap", 1),
            Self::Operation(_, f, names, _) => (f.label(), names.len()),
        }
    }

    fn include(&self, groups: &mut Groups, runtime: bool) {
        match self {
            Self::Direct(..) | Self::Project(..) => {
                groups.contracts = true;
                groups.runtime = runtime;
                if let Self::Direct(_, _, Some((feature, _))) = self {
                    groups.readers.insert(feature.model().into());
                }
            }
            Self::Contracts(p) => {
                groups.readers.insert(p.feature.model().into());
            }
            Self::State(..) => groups.state = true,
            Self::Heap(..) => groups.objects = true,
            Self::Operation(_, f, ..) => {
                groups.readers.insert(f.model().into());
            }
        }
    }

    fn verify(&self, work: &Path, opts: &Options) -> Result<Verdict> {
        let (_, count) = self.describe();
        if count == 0 {
            return Err("empty contract inventory".into());
        }
        if let Self::Contracts(input) = self {
            let outputs = input.emit(work)?;
            let report =
                proof::operations::verify_contract_project(work, input, &outputs, Model::Batch)?;
            return Verdict::operation(count, None, report);
        }
        if let Self::Project(input, p) = self {
            input.check(work)?;
            let r = proof::check_project(work, p, input, opts.mode, opts.runtime, Model::Batch)?;
            return Verdict::direct(count, opts.mode, r);
        }
        let source = match self {
            Self::Direct(source, ..)
            | Self::State(source, ..)
            | Self::Heap(source, _)
            | Self::Operation(source, ..) => source,
            Self::Project(..) | Self::Contracts(..) => unreachable!(),
        };
        // emit_checked runs the strict compiler with noEmitOnError, isolates
        // type roots, checks the snapshot again and validates the JS syntax.
        let language = match self {
            Self::Operation(_, feature, ..) => feature.language(),
            _ => crate::Language::Ts,
        };
        fs::write(work.join(language.snapshot()), source)?;
        if let Self::Operation(_, f, names, _) = self {
            if f.type_only() {
                let rejected = f.check_types(&crate::compiler(), work, source)?;
                let report = f.verify_types(work, source, names, &rejected, Model::Batch)?;
                return Verdict::operation(count, None, report);
            }
        }
        let target = match self {
            Self::Operation(_, feature, ..) => feature.target(),
            _ => crate::ModuleTarget::Es,
        };
        let js = if let Self::Operation(_, _, _, Some(decl)) = self {
            decl.emit(work, source)?
        } else {
            javascript::emit_language(work, source, language, target)?
        };
        if let Self::Direct(_, p, callback) = self {
            // The specialized path can prove equivalence via reachable
            // states or produce a shortest witness. Retain general contracts
            // when its reader or proof does not accept this program.
            let alternate_error = if let Some((feature, names)) = callback {
                match feature.verify(
                    work,
                    Texts {
                        source,
                        js: &js,
                        declaration: None,
                    },
                    names.clone(),
                    Model::Batch,
                ) {
                    Ok(r) => return Verdict::operation(count, Some(feature.label()), r),
                    Err(err) => Some(err),
                }
            } else {
                None
            };
            return match proof::check_emitted(
                work,
                p,
                source,
                opts.mode,
                opts.runtime,
                Model::Batch,
                &js,
            ) {
                Ok(report) => Verdict::direct(count, opts.mode, report),
                Err(err) => match alternate_error {
                    Some(other) => {
                        Err(format!("{err}\nArray contract check also failed\n{other}").into())
                    }
                    None => Err(err),
                },
            };
        }
        let report = match self {
            Self::State(_, surface, _) => effects::verify(work, source, &js, surface, Model::Batch),
            Self::Heap(_, name) => effects::heap::verify(work, source, &js, name, Model::Batch),
            Self::Operation(_, f, names, declaration) => f.verify(
                work,
                Texts {
                    source,
                    js: &js,
                    declaration: declaration.as_ref(),
                },
                names.clone(),
                Model::Batch,
            ),
            _ => unreachable!(),
        }?;
        Verdict::operation(count, None, report)
    }
}

#[derive(Default, Clone, Copy)]
struct Counts {
    proved: usize,
    refuted: usize,
    unknown: usize,
}

impl Counts {
    fn checked(total: usize, refuted: usize, unknown: usize) -> Result<Self> {
        let proved = total
            .checked_sub(refuted)
            .and_then(|n| n.checked_sub(unknown))
            .ok_or("invalid verification counts")?;
        Ok(Self {
            proved,
            refuted,
            unknown,
        })
    }

    fn include(&mut self, other: Self) {
        self.proved += other.proved;
        self.refuted += other.refuted;
        self.unknown += other.unknown;
    }

    fn json(self) -> Value {
        json!({"proved":self.proved, "refuted":self.refuted, "unknown":self.unknown,
            "total":self.proved + self.refuted + self.unknown})
    }
}

#[derive(Default)]
struct Verdict {
    type_instances: Option<Vec<usize>>,
    generic_inputs: Option<Vec<bool>>,
    predicate_inputs: Option<Vec<bool>>,
    normal_returns: Option<Vec<bool>>,
    selected: Option<&'static str>,
    claims: Counts,
    unique: Option<Counts>,
    total: Option<Counts>,
    messages: Vec<String>,
}

impl Verdict {
    fn operation(count: usize, selected: Option<&'static str>, r: effects::Report) -> Result<Self> {
        if r.messages.len() != count {
            return Err("incomplete contract report".into());
        }
        Ok(Self {
            type_instances: r.type_instances,
            generic_inputs: r.generic_inputs,
            predicate_inputs: r.predicate_inputs,
            normal_returns: r.normal_returns,
            claims: Counts::checked(count, r.failures, 0)?,
            messages: r.messages,
            selected,
            ..Self::default()
        })
    }

    fn direct(count: usize, mode: Mode, r: proof::Report) -> Result<Self> {
        if !r.translated.is_empty() {
            return Err("missing direct source evidence".into());
        }
        let quality = |required: bool, summary: Option<Summary>| -> Result<Option<Counts>> {
            match (required && r.failures == 0, summary) {
                (true, Some(s)) => Ok(Some(Counts::checked(count, s.refuted, s.unknown)?)),
                (false, None) => Ok(None),
                _ => Err("incomplete specification audit".into()),
            }
        };
        Ok(Self {
            selected: None,
            type_instances: None,
            generic_inputs: None,
            predicate_inputs: None,
            normal_returns: None,
            claims: Counts::checked(count, r.failures, r.unknown)?,
            unique: quality(mode.unique(), r.uniqueness)?,
            total: quality(mode.total(), r.totality)?,
            messages: r.messages,
        })
    }

    fn status(&self) -> &'static str {
        let checks = [Some(self.claims), self.unique, self.total];
        if checks.iter().flatten().any(|c| c.unknown != 0) {
            "unknown"
        } else if checks.iter().flatten().any(|c| c.refuted != 0) {
            "refuted"
        } else {
            "proved"
        }
    }
}

struct Item<'a> {
    path: &'a Path,
    input: std::result::Result<Input, String>,
    read_us: u64,
}

struct Row {
    verdict: Verdict,
    error: Option<String>,
    verification_us: Option<u64>,
    lean: lean_time::Times,
}

impl Item<'_> {
    fn check(&self, work: &Path, opts: &Options) -> Row {
        let start = Instant::now();
        let (result, lean) = lean_time::measure(|| {
            self.input
                .as_ref()
                .map_err(Clone::clone)
                .and_then(|i| i.verify(work, opts).map_err(|e| e.to_string()))
        });
        let verification_us = self.input.is_ok().then(|| micros(start));
        match result {
            Ok(verdict) => Row {
                verdict,
                error: None,
                verification_us,
                lean,
            },
            Err(message) => {
                let unknown = self.input.as_ref().map_or(0, |i| i.describe().1);
                Row {
                    verdict: Verdict {
                        claims: Counts {
                            unknown,
                            ..Counts::default()
                        },
                        ..Verdict::default()
                    },
                    error: Some(message),
                    verification_us,
                    lean,
                }
            }
        }
    }
}

fn collect(opts: &Options) -> Result<(Value, ExitCode)> {
    let start = Instant::now();
    let mut groups = Groups::default();
    let items: Vec<_> = opts
        .paths
        .iter()
        .map(|path| {
            let read = Instant::now();
            let input = Input::read(path, opts).map_err(|e| e.to_string());
            if let Ok(i) = &input {
                i.include(&mut groups, opts.runtime.enabled());
            }
            Item {
                path,
                input,
                read_us: micros(read),
            }
        })
        .collect();
    let read_us = micros(start);
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let accepted = items.iter().filter(|item| item.input.is_ok()).count();
    let cold = if accepted > 0 {
        let at = Instant::now();
        groups.prepare(&work)?;
        Some(micros(at))
    } else {
        None
    };
    let batch = Instant::now();
    let jobs = opts.jobs.min(accepted.max(1));
    let workers = if jobs > 1 {
        worker_dirs(&work, jobs)?
    } else {
        vec![work]
    };
    let rows = ordered(&workers, &items, |work, item| item.check(work, opts))?;
    let batch_us = micros(batch);
    let mut files = Counts::default();
    let mut claims = Counts::default();
    let mut type_instances = 0usize;
    let mut domains = report::DomainCounts::default();
    let mut predicates = report::DomainCounts::default();
    let mut normal = report::DomainCounts::default();
    let mut unique = Counts::default();
    let mut total = Counts::default();
    let mut reports = Vec::with_capacity(items.len());
    let mut timings = Vec::with_capacity(accepted);
    let lean = lean_time::summary(rows.iter().map(|row| row.lean));
    for (item, row) in items.iter().zip(rows) {
        let result = row.verdict;
        let (kind, expected) = item.input.as_ref().map_or(("unsupported", None), |i| {
            let (name, n) = i.describe();
            (name, Some(n))
        });
        let status = if row.error.is_some() {
            "unknown"
        } else {
            result.status()
        };
        match status {
            "proved" => files.proved += 1,
            "refuted" => files.refuted += 1,
            _ => files.unknown += 1,
        }
        claims.include(result.claims);
        type_instances += result.type_instances.iter().flatten().sum::<usize>();
        domains.include(result.generic_inputs.as_deref());
        predicates.include(result.predicate_inputs.as_deref());
        normal.include(result.normal_returns.as_deref());
        if let Some(c) = result.unique {
            unique.include(c);
        }
        if let Some(c) = result.total {
            total.include(c);
        }
        if let Some(us) = row.verification_us {
            timings.push(us);
        }
        reports.push(json!({
            "path":item.path.to_string_lossy(), "status":status, "kind":result.selected.unwrap_or(kind),
            "expected_claims":expected, "claims":result.claims.json(), "type_instances":result.type_instances,
            "generic_inputs":result.generic_inputs,
            "predicate_inputs":result.predicate_inputs,"normal_returns":result.normal_returns,
            "uniqueness":result.unique.map(Counts::json), "totality":result.total.map(Counts::json),
            "messages":result.messages, "error":row.error,
            "read_us":item.read_us, "verify_us":row.verification_us,"lean":row.lean.json(),
        }));
    }
    let code = if files.unknown > 0 {
        ExitCode::from(2)
    } else if files.refuted > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    };
    let elapsed_us = micros(start);
    Ok((
        json!({
            "schema":report::SCHEMA, "command":"batch", "ok":code == ExitCode::SUCCESS,
            "requirements":{"emission":!opts.type_level, "type_level":opts.type_level, "project":opts.project, "ecma":opts.runtime.enabled(), "pure": opts.runtime == Runtime::Pure, "pure_text": opts.runtime == Runtime::PureText,
                "unique":opts.mode.unique(),"total_spec":opts.mode.total()},
            "type_instances":type_instances, "generic_domains":domains.checked, "empty_generic_domains":domains.empty,
            "predicate_domains":predicates.checked, "empty_predicate_domains":predicates.empty,
            "normal_return_checks":normal.checked, "no_normal_returns":normal.empty,
            "files":files.json(), "unclassified_files":items.len()-accepted, "claims":claims.json(),
            "uniqueness":opts.mode.unique().then(|| unique.json()),
            "totality":opts.mode.total().then(|| total.json()),
            "performance":{
                "slowest_files":super::profile::slowest_files(&reports),
                "jobs":jobs, "read_us":read_us, "cold_build_us":cold, "batch_us":batch_us,
                "elapsed_us":elapsed_us, "verification":report::timing(timings), "lean":lean,
                "checked_claims_per_minute":report::throughput(claims.proved + claims.refuted, batch_us),
                "cold_checked_claims_per_minute":report::throughput(claims.proved + claims.refuted,elapsed_us),
                "batch_files_per_minute":(accepted>0 && batch_us>0)
                    .then(|| 60_000_000.0 * accepted as f64 / batch_us as f64),
                "memory":report::memory()
            },
            "results":reports
        }),
        code,
    ))
}

pub(crate) fn run(args: &[OsString]) -> Result<ExitCode> {
    let result = Options::parse(args).and_then(|opts| collect(&opts).map(|r| (opts.json, r)));
    let (json, (report, code)) = match result {
        Ok(ok) => ok,
        Err(e) => {
            if args.iter().any(|s| s == "--json") {
                let error = json!({"schema":report::SCHEMA,"command":"batch","ok":false,"error":e.to_string()});
                println!("{error}");
            }
            return Err(e);
        }
    };
    if json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        for row in report["results"].as_array().expect("batch results") {
            let file = row["path"].as_str().expect("path");
            let status = row["status"].as_str().expect("status");
            println!("{file}: {status}");
            for msg in row["messages"].as_array().expect("messages") {
                println!("  {}", msg.as_str().expect("message"));
            }
            if let Some(err) = row["error"].as_str() {
                eprintln!("{file}: {err}");
            }
        }
        for key in ["files", "claims", "uniqueness", "totality"] {
            let n = &report[key];
            if !n.is_null() {
                println!(
                    "{key}: {} proved, {} refuted, {} unknown",
                    n["proved"], n["refuted"], n["unknown"]
                );
            }
        }
        let perf = &report["performance"];
        println!(
            "Elapsed {:.3}s, including {:.3}s preparing Lean",
            perf["elapsed_us"].as_f64().unwrap_or_default() / 1e6,
            perf["cold_build_us"].as_f64().unwrap_or_default() / 1e6
        );
    }
    Ok(code)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        harness::{registry, Goal, Stage, Suite},
        ROOT,
    };

    #[test]
    fn only_explicit_contracts_are_automatically_selected() -> Result<()> {
        let mut opts = Options::parse(&["f.ts".into()])?;
        for case in registry(Stage::Verify) {
            let path = ROOT.join("proofs").join(&case.path);
            opts.type_level = matches!(case.suite, Suite::Operation(f, _) if f.type_only());
            opts.contract_project = match case.suite {
                Suite::Operation(f, _) if f.contract_project() => Some(f),
                _ => None,
            };
            opts.project =
                opts.contract_project.is_some() || matches!(case.suite, Suite::Project(_));
            let input = Input::read(&path, &opts);
            if case.suite.contracts() > 0 {
                let report = input.map_err(|e| format!("{}: {e}", case.id))?;
                // This grammar is also covered by the ordinary verifier. The
                // batch route keeps its extra quality checks available. The
                // dedicated reader must independently recognize the same inputs.
                let label = if let Suite::Operation(
                    feature @ (Feature::ArrayRead
                    | Feature::ArrayMethods
                    | Feature::ArraySearch
                    | Feature::ArrayIndexed),
                    _,
                ) = case.suite
                {
                    let source = crate::read_ts(&path)?;
                    let file = program::parse_checked(&source)?;
                    assert_eq!(
                        Feature::contract(&file).map(|(f, _)| f),
                        Some(feature),
                        "{}",
                        case.id
                    );
                    match case.id.as_str() {
                        "arrays/arrayFind" | "arrays/arrayLastMatch" | "arrays/arrayQuadratic" => {
                            feature.label()
                        }
                        _ => "contract",
                    }
                } else {
                    case.suite.label()
                };
                assert_eq!(
                    report.describe(),
                    (label, case.suite.contracts()),
                    "{}",
                    case.id
                );
            } else if matches!(case.suite, Suite::Operation(_, Goal::Semantics)) {
                assert!(input.is_err(), "unexpected contract in {}", case.id);
            }
        }
        Ok(())
    }

    #[test]
    fn callbacks_use_decisions_without_weakening_additional_requirements() -> Result<()> {
        let ordinary = Options::parse(&["f.ts".into()])?;
        let dir = tempfile::tempdir()?;
        let arbitrary = dir.path().join("unrelated-name.ts");
        for (id, feature) in [
            ("pipelineFixed", Feature::ArrayMethods),
            ("arraySquareFault", Feature::ArraySearch),
        ] {
            fs::copy(ROOT.join(format!("proofs/arrays/{id}.ts")), &arbitrary)?;
            let input = Input::read(&arbitrary, &ordinary)?;
            assert!(matches!(input,Input::Direct(_,_,Some((f,_))) if f==feature));
            let mut groups = Groups::default();
            input.include(&mut groups, false);
            assert!(groups.contracts && groups.readers.contains(feature.model()));
            for flag in [
                "--require-ecma",
                "--pure",
                "--pure-text",
                "--require-unique",
                "--require-total-spec",
            ] {
                let strict = Options::parse(&[flag.into(), "f.ts".into()])?;
                assert!(matches!(
                    Input::read(&arbitrary, &strict)?,
                    Input::Direct(_, _, None)
                ));
            }
        }
        fs::write(&arbitrary, "export function size(xs: readonly bigint[]): boolean { return xs.length > 0; }
            function size_ensures(xs: readonly bigint[], result: boolean): boolean { return result === (xs.length !== 0); }")?;
        assert!(matches!(
            Input::read(&arbitrary, &ordinary)?,
            Input::Direct(_, _, None)
        ));
        Ok(())
    }

    #[test]
    fn import_types_batch_rejects_a_shadowing_implementation() -> Result<()> {
        use std::fs;
        let tmp = tempfile::tempdir()?;
        let entry = tmp.path().join("invoice.ts");
        let opts = Options::parse(&[entry.clone().into()])?;
        let base = ROOT.join("proofs/imports");
        fs::copy(base.join("invoice.ts"), &entry)?;
        fs::copy(base.join("types.d.ts"), tmp.path().join("types.d.ts"))?;
        assert!(matches!(
            Input::read(&entry, &opts)?,
            Input::Operation(_, Feature::ImportTypes, ..)
        ));
        for name in ["types.ts", "types.tsx"] {
            let shadow = tmp.path().join(name);
            fs::copy(&entry, &shadow)?;
            assert!(Input::read(&entry, &opts).is_err());
            if name == "types.ts" {
                assert!(Input::read(&shadow, &opts).is_err());
            }
            fs::remove_file(shadow)?;
        }
        Ok(())
    }

    #[test]
    fn namespace_project_batches_select_only_the_explicit_reader() -> Result<()> {
        let entry = ROOT.join("proofs/namespace/project/shop.ts");
        for (a, b) in [("--namespace", "--project"), ("--project", "--namespace")] {
            let opts = Options::parse(&[a.into(), b.into(), entry.clone().into()])?;
            let input = Input::read(&entry, &opts)?;
            assert_eq!(input.describe(), (Feature::NamespaceProject.label(), 6));
            let mut groups = Groups::default();
            input.include(&mut groups, false);
            assert!(groups.readers.contains(Feature::NamespaceProject.model()));
            assert!(!groups.contracts && !groups.runtime);
        }
        assert!(Options::parse(&["--namespace".into(), "f.ts".into()]).is_err());
        for flag in ["--namespace", "--commonjs", "--pure", "--require-unique"] {
            assert!(Options::parse(&[
                "--project".into(),
                "--namespace".into(),
                flag.into(),
                "f.ts".into()
            ])
            .is_err());
        }
        Ok(())
    }

    #[test]
    fn source_only_batches_are_explicit() -> Result<()> {
        let type_only = Options::parse(&["--type-level".into(), "f.ts".into()])?;
        let ordinary = Options::parse(&["f.ts".into()])?;
        let alias = ROOT.join("proofs/types/conditional.ts");
        assert!(Input::read(&alias, &type_only).is_ok());
        assert!(Input::read(&alias, &ordinary).is_err());
        assert!(Input::read(&ROOT.join("proofs/runtime/pure.ts"), &type_only).is_err());
        for flag in [
            "--type-level",
            "--require-ecma",
            "--pure",
            "--pure-text",
            "--project",
            "--commonjs",
            "--namespace",
            "--require-total-spec",
            "--require-unique",
        ] {
            assert!(Options::parse(&["--type-level".into(), flag.into(), "f.ts".into()]).is_err());
        }
        Ok(())
    }

    #[test]
    fn extra_requirements_never_fall_back_to_a_different_proof() -> Result<()> {
        for flag in [
            "--require-ecma",
            "--pure",
            "--pure-text",
            "--require-unique",
            "--require-total-spec",
        ] {
            let opts = Options::parse(&[flag.into(), "f.ts".into()])?;
            assert!(Input::read(&ROOT.join("proofs/jsx/render.tsx"), &opts).is_err());
            for id in [
                "state/update",
                "control/for",
                "async/then",
                "objects/transfer",
            ] {
                assert!(Input::read(&ROOT.join(format!("proofs/{id}.ts")), &opts).is_err());
            }
        }
        Ok(())
    }

    #[test]
    fn distinguish_refuted_quality_from_missing_evidence() -> Result<()> {
        let mock = |uniqueness, totality| proof::Report {
            certificate: String::new(),
            failures: 0,
            unknown: 0,
            uniqueness,
            totality,
            translated: vec![],
            messages: vec![],
        };
        let bad = Some(Summary {
            refuted: 1,
            unknown: 0,
        });
        let missing = Some(Summary {
            refuted: 0,
            unknown: 1,
        });
        assert_eq!(
            Verdict::direct(1, Mode::Unique, mock(bad, None))?.status(),
            "refuted"
        );
        assert_eq!(
            Verdict::direct(1, Mode::Total, mock(None, missing))?.status(),
            "unknown"
        );
        assert!(Verdict::direct(1, Mode::Exact, mock(None, None)).is_err());
        assert!(Counts::checked(1, 1, 1).is_err());
        Ok(())
    }
}
