//! Produce an explicit untyped program and verify every JS procedure
//! against the independently derived source semantics. A refutation caused
//! by an erased assertion checks the actual JS result on its witness.
//! Search is only a source of numeric syntax suggestions. The certificate
//! re-reads the output, checks lookup and exhausts the original task list.
pub(super) mod plan;
mod recursion;
pub(super) mod text;
use super::{
    encode_text, input_condition, project, Check, Evidence, Model, Obligation, Program, Result,
    Sort,
};
use std::fmt::Write;

fn reader(input: Evidence<'_>) -> Result<&'static str> {
    match input {
        Evidence::JavaScript(_) => Ok("ECMA.read emittedText"),
        Evidence::Project(_, Some(_)) => Ok("ECMA.readProject emittedModules"),
        _ => Err("JavaScript evaluation requires the emitted code".into()),
    }
}

pub(super) fn probe(code: &mut String, input: Evidence<'_>, mode: Model) -> Result<()> {
    let read = reader(input)?;
    match mode {
        Model::FreshModules | Model::Batch => code.insert_str(0, "import EcmaSearch\n"),
        Model::Standalone => super::library::append(code, "EcmaSearch", super::ECMA_MODELS)?,
    }
    match input {
        Evidence::JavaScript(js) => encode_text(code, "emittedText", js)?,
        Evidence::Project(_, Some(outputs)) => project::output_modules(code, outputs)?,
        _ => return Err("missing emitted code".into()),
    }
    writeln!(
        code,
        "#eval IO.println \"ecma-begin\"\n#eval ECMA.suggest ({read})"
    )?;
    Ok(())
}

struct Rules {
    scope: &'static str,
    red: &'static str,
    prefix: &'static str,
    extra: &'static str,
}

const ORDINARY: Rules = Rules {
    scope: "ECMA",
    red: "ECMA.Eval.red",
    prefix: "runtime",
    extra: ", ECMA.Eval.Symbolic.enter, ECMA.Eval.Symbolic.lit, ECMA.Eval.Symbolic.get,
        ECMA.Eval.Symbolic.una, ECMA.Eval.Symbolic.bin, ECMA.Eval.Symbolic.cond,
        ECMA.Eval.Symbolic.bind, ECMA.Eval.Symbolic.prim, ECMA.Eval.Symbolic.call,
        ECMA.Eval.Symbolic.nil, ECMA.Eval.Symbolic.cons",
};

pub(super) struct Plan {
    project: bool,
    read: &'static str,
    functions: Vec<String>,
    ambient: Option<(usize, &'static str)>,
}

fn projection(hint: &str) -> bool {
    hint.split_whitespace().next() == Some("implementation.projection")
}

impl Plan {
    pub(super) fn parse(data: &str, input: Evidence<'_>, count: usize) -> Result<Self> {
        let mut functions = Vec::new();
        let mut ambient = None;
        for line in data.lines() {
            let raw = line
                .strip_prefix("ecma ")
                .ok_or("missing JavaScript syntax tag")?;
            if raw == "unsupported" {
                return Err("emitted JavaScript is outside the ECMA direct-call fragment".into());
            }
            let (function, exposure) = plan::procedure(raw)?;
            if let Some(op) = exposure {
                if ambient.is_none_or(|(_, previous)| plan::text_read(previous)) {
                    ambient = Some((functions.len(), op));
                }
            }
            functions.push(function);
        }
        if functions.len() != count || count == 0 {
            return Err("incomplete JavaScript procedure list".into());
        }
        Ok(Self {
            project: matches!(input, Evidence::Project(..)),
            read: reader(input)?,
            functions,
            ambient,
        })
    }

    pub(super) fn check_isolation(&self, typed_text: bool) -> Result<()> {
        if let Some((index, op)) = self.ambient {
            if typed_text {
                if plan::text_read(op) {
                    return Ok(());
                }
                return Err(format!(
                    "--pure-text does not support JS declaration {} ({op})",
                    index + 1
                )
                .into());
            }
            return Err(format!(
                "--pure cannot establish isolation for JS declaration {} ({op}): ambient calls and property reads are outside the supported fragment", index + 1
            ).into());
        }
        Ok(())
    }

    pub(super) fn correspondence(
        &self,
        code: &mut String,
        audits: &mut Vec<String>,
        program: &Program,
        hints: &[String],
        typed_text: bool,
    ) -> Result<()> {
        if typed_text && (!program.recursive.is_empty() || hints.iter().any(|s| projection(s))) {
            return Err(
                "--pure-text requires a nonrecursive program with a typed result for every call"
                    .into(),
            );
        }
        let rules = if typed_text { &text::TEXT } else { &ORDINARY };
        let Rules {
            scope,
            red,
            prefix,
            extra,
        } = rules;
        writeln!(
            code,
            "section
set_option maxRecDepth 92000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
def jsProgram : ECMA.Program := [
  {}
]
theorem runtime_read : {} = some jsProgram := by rfl'
theorem runtime_closed : ECMA.Closed jsProgram :=
  ECMA.{}_closed runtime_read",
            self.functions.join(",\n  "),
            self.read,
            if self.project { "readProject" } else { "read" }
        )?;
        audits.extend(["runtime_read".into(), "runtime_closed".into()]);
        if self.project {
            code.push_str(
                "theorem runtime_linked : ECMA.Linked emittedModules jsProgram :=
  ECMA.readProject_linked runtime_read\n",
            );
            audits.push("runtime_linked".into());
        }
        code.push_str(
            "theorem runtime_scope : ECMA.Scoped jsProgram := by decide +kernel
theorem runtime_literals : ECMA.LiteralsValid jsProgram := by decide +kernel
theorem runtime_safe (file name : ECMA.Ident) (vs : List Value) :
    ¬ ECMA.Invokes jsProgram file name vs (.error .referenceError) :=
  runtime_scope.no_reference_error runtime_closed file name vs
",
        );
        audits.extend([
            "runtime_scope".into(),
            "runtime_literals".into(),
            "runtime_safe".into(),
        ]);
        if program.recursive.is_empty() {
            code.push_str("theorem runtime_bound : ECMA.Bounded jsProgram := by decide +kernel
theorem runtime_acyclic (f : ECMA.Proc) : ¬ Relation.TransGen (ECMA.StaticCall jsProgram) f f :=
  runtime_bound.acyclic f
theorem runtime_terminates {f : ECMA.Proc} (hf : f ∈ jsProgram) (vs : List Value) :
    ECMA.run jsProgram (ECMA.cost jsProgram f) (ECMA.start f vs) ≠ .outOfFuel :=
  runtime_bound.terminates hf vs
theorem runtime_interpreter {f : ECMA.Proc} {file name : ECMA.Ident} {c : ECMA.Completion}
    (found : ECMA.findProc jsProgram file name = some f) (vs : List Value) :
    ECMA.invoke jsProgram (ECMA.cost jsProgram f) file name vs = .done c ↔ ECMA.Invokes jsProgram file name vs c :=
  runtime_bound.invoke_iff found vs
theorem runtime_evaluator {f : ECMA.Proc} (hf : f ∈ jsProgram) (vs : List Value)
    {c : ECMA.Completion} :
    ECMA.Eval.eval jsProgram (ECMA.cost jsProgram f + 1) f vs = some c ↔
    ECMA.Red jsProgram (ECMA.start f vs) c :=
  ECMA.Eval.bounded_iff runtime_bound hf vs
theorem runtime_unsupported {f : ECMA.Proc} (hf : f ∈ jsProgram) (vs : List Value) :
    ECMA.Eval.eval jsProgram (ECMA.cost jsProgram f + 1) f vs = none ↔
    ECMA.run jsProgram (ECMA.cost jsProgram f) (ECMA.start f vs) = .unsupported :=
  ECMA.Eval.unsupported_iff runtime_bound hf vs\n");
            for name in [
                "bound",
                "acyclic",
                "terminates",
                "interpreter",
                "evaluator",
                "unsupported",
            ] {
                audits.push(format!("runtime_{name}"));
            }
        } else {
            recursion::correspondence(code, audits, program)?;
        }
        let mut followed = String::new();
        let mut complete = true;
        for (i, (_, task)) in program.claims.iter().enumerate() {
            match task {
                Obligation::Guard(id) => {
                    writeln!(code, "theorem {prefix}{id} : {scope}.Guard jsProgram sourceText declarations {id} := by
  apply {scope}.guard read_guard{i}
  intro v valid accepted
  refine ⟨jsProgram[{id}]'(by decide), by rfl', by rfl', {red} (n := {}) ?_⟩
  cases v <;> first | rfl' | (simp_all [{SIMPLIFY}{extra}, p{i}, pred{id}, ECMA.typeName] <;> grind)",
                        self.functions.len())?;
                    if typed_text {
                        text::forget(code, audits, *id, "Guard")?;
                    }
                    audits.push(format!("runtime{id}"));
                    write!(followed, "{prefix}{id}, ")?;
                }
                Obligation::Function {
                    implementation,
                    contract,
                    params,
                    result,
                } => {
                    // An invalid projection does not have a corresponding JS throw.
                    // Replay that implementation at its witness in consequences.
                    if projection(&hints[i]) {
                        complete = false;
                    } else {
                        self.function(
                            code,
                            program,
                            i,
                            *implementation,
                            params,
                            *result,
                            false,
                            rules,
                        )?;
                        if typed_text {
                            text::forget(code, audits, *implementation, "Function")?;
                        }
                        audits.push(format!("runtime{implementation}"));
                    }
                    let mut post = params.clone();
                    post.push(*result);
                    self.function(code, program, i, *contract, &post, Sort::Bool, true, rules)?;
                    if typed_text {
                        text::forget(code, audits, *contract, "Function")?;
                    }
                    audits.push(format!("runtime{contract}"));
                    write!(followed, "⟨{prefix}{implementation}, {prefix}{contract}⟩, ")?;
                }
            }
        }
        if !complete {
            code.push_str("end\n");
            return Ok(());
        }
        if typed_text {
            text::follows(code, audits, &followed)?;
        } else {
            writeln!(
                code,
                "theorem runtime_matches : ECMA.Matches jsProgram sourceText declarations := by
  refine ⟨canonical, by decide +kernel, ?_⟩
  rw [pairing]
  exact ⟨{followed}trivial⟩
end"
            )?;
        }
        audits.push("runtime_matches".into());
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn function(
        &self,
        code: &mut String,
        program: &Program,
        task: usize,
        id: usize,
        params: &[Sort],
        result: Sort,
        post: bool,
        rules: &Rules,
    ) -> Result<()> {
        let Rules {
            scope,
            red,
            prefix,
            extra,
        } = rules;
        if program.recursive.contains(&id) {
            return recursion::implementation(code, task, id);
        }
        let part = if post { 2 } else { 1 };
        let mut inputs = Vec::new();
        let mut args = String::new();
        let mut intro = String::new();
        let mut cases = String::new();
        let mut lengths = String::new();
        let mut facts = (*extra).to_owned();
        let proc = self
            .functions
            .get(id)
            .ok_or("missing JavaScript procedure")?;
        let indexed = proc.contains(".textIndex");
        let union = params.iter().any(|s| matches!(s, Sort::Union(_)));
        let key = params.iter().position(|s| *s == Sort::Number);
        let chain_index = union && indexed && key.is_some();
        for (j, &sort) in params.iter().enumerate() {
            let x = format!("x{j}");
            write!(intro, " {x}")?;
            write!(args, " {x}")?;
            if input_condition(program, sort, &x).is_some() {
                write!(intro, " valid{j}")?;
            }
            if matches!(sort, Sort::Text) {
                write!(
                    lengths,
                    "\n  have ⟨len{j}, int{j}⟩ := ECMA.Eval.Symbolic.length {x} valid{j}
  have size{j} : {x}.length < 9007199254740992 := valid{j}"
                )?;
                write!(facts, ", len{j}, int{j}, size{j},
        ECMA.Eval.Symbolic.text_position {x} valid{j},
        ECMA.Eval.Symbolic.length_le_ord {x} valid{j}, ECMA.Eval.Symbolic.length_gt_ord {x} valid{j},
        ECMA.Eval.Symbolic.length_is_one {x} valid{j}")?;
                // Dynamic indices stay wrapped in JSNumber in guards with no
                // indexed access. The ordinal forms cover destructured indices.
                if !indexed && params.contains(&Sort::Number) {
                    write!(
                        facts,
                        ", ECMA.Eval.Symbolic.length_eq {x} valid{j}, ECMA.Eval.Symbolic.length_eq_rev {x} valid{j},
        ECMA.Eval.Symbolic.length_le {x} valid{j},
        ECMA.Eval.Symbolic.length_gt {x} valid{j}"
                    )?;
                }
                if proc.contains(".ge ") || proc.contains(".le ") {
                    for (k, other) in params.iter().enumerate() {
                        if matches!(other, Sort::Text) {
                            write!(
                                facts,
                                ", ECMA.Eval.Symbolic.sizes_ge {x} x{k} valid{j} valid{k}"
                            )?;
                        }
                    }
                }
            }
            if matches!(sort, Sort::Number) && indexed && !chain_index {
                write!(cases, "cases {x} <;> ")?;
            }
            if matches!(sort, Sort::Union(_)) {
                write!(
                    cases,
                    "cases {x} <;> simp [Source.Scalar.Domain.tags] at valid{j} <;> "
                )?;
                union_text_cases(&mut cases, j, proc, key)?;
            }
            inputs.push(if matches!(sort, Sort::Union(_)) {
                x
            } else {
                format!("{} {x}", wrap(sort)?)
            });
        }
        let args_intro = if intro.is_empty() {
            String::new()
        } else {
            format!("\n  intro{intro}")
        };
        let wrap = wrap(result)?;
        if union || (indexed && (key.is_some() || proc.contains(".length "))) {
            facts.push_str(", -JSNum.lt, ECMA.Eval.Symbolic.lt_zero_ord");
        }
        if chain_index {
            facts.push_str(", -JSNumber.inBounds, ECMA.Eval.Symbolic.optional_index");
        }
        if proc.contains("4607182418800017408") {
            facts.push_str(
                ", ECMA.Eval.Symbolic.one_before, ECMA.Eval.Symbolic.one_ordinal,
        ECMA.Eval.Symbolic.one_isInteger",
            );
        }
        let simplify = if union {
            format!("*, {SIMPLIFY}{facts}, ECMA.Eval.Symbolic.zero_length, JSText.limit")
        } else {
            format!("{SIMPLIFY}{facts}, JSText.limit")
        };
        let finish = if params.is_empty() {
            "(first | rfl' | grind)"
        } else {
            "grind"
        };
        let context = if union { "" } else { "*, " };
        let solve = format!("(repeat' (split_guard <;> simp [{context}{simplify}])) <;> {finish}");
        let safe = if params.is_empty() {
            format!("(simp [{simplify}] <;> {solve})")
        } else {
            format!("first | exact True.intro | (simp [{simplify}] <;> {solve})")
        };
        writeln!(
            code,
            "theorem {prefix}{id} : {scope}.Function jsProgram sourceText declarations {id} := by
  apply {scope}.function signature{task}.{part}{args_intro}{lengths}
  refine {scope}.mirrors_observed (wrap := {wrap}) (vs := [{}])
    (interpret{id}{args}) (by rfl') (fun _ => rfl) ?_ ?_",
            inputs.join(", ")
        )?;
        if !program.callees[&id].is_disjoint(&program.recursive) {
            return recursion::calls(code, program, id, &cases, &simplify, &solve);
        }
        writeln!(
            code,
            "  · {cases}{safe}
  · refine ⟨jsProgram[{id}]'(by decide), by rfl', by rfl', {red} (n := {}) ?_⟩
    {cases}simp [{simplify}] <;> {solve}",
            self.functions.len()
        )?;
        Ok(())
    }
}

// After splitting a primitive union, only the string constructor supplies
// a valid UTF-16 payload. Its length is an exact integer in the JS rules.
// Split on the same observation in both executions before simplifying a
// chain, to avoid expanding all combinations of missing receivers and keys.
fn union_text_cases(cases: &mut String, j: usize, proc: &str, number: Option<usize>) -> Result<()> {
    write!(cases, "(try (rename_i s{j}; have text{j} : JSText.Valid s{j} := valid{j}; have ⟨lng{j}, exact{j}⟩ := ECMA.Eval.Symbolic.length s{j} text{j}; have ord{j} := ECMA.Eval.Symbolic.length_gt_ord s{j} text{j}; have zero{j} := ECMA.Eval.Symbolic.length_is_zero s{j} text{j}")?;
    if proc.contains(".textIndex") {
        if let Some(k) = number {
            write!(cases, "; cases hit{j} : x{k}.inBounds s{j}.length")?;
        } else {
            // For a literal index, optional access may guard the projection
            // by testing for an empty string before inspecting its length.
            write!(cases, "; by_cases empty{j} : s{j} = []")?;
        }
    } else if let Some(k) = number.filter(|_| proc.contains(".textAt")) {
        write!(cases, "; cases atKey{j} : Offset.at? s{j} x{k}.offset")?;
    } else if proc.contains(".add ") && proc.contains(".length ") {
        // Room to append one UTF-16 unit without overflowing the JS limit.
        write!(
            cases,
            "; by_cases room{j} : (s{j}.length : Int) < 9007199254740991"
        )?;
    }
    cases.push_str(")) <;> ");
    Ok(())
}

fn wrap(sort: Sort) -> Result<&'static str> {
    match sort {
        Sort::Bool => Ok("Value.bool"),
        Sort::Big => Ok("Value.big"),
        Sort::Number => Ok("Value.num"),
        Sort::Text | Sort::Labels(_) => Ok("Value.str"),
        Sort::Union(_) => Ok("id"),
        Sort::Record(_) | Sort::Array(_) => {
            Err("ECMA evaluation requires primitive parameter and result types".into())
        }
    }
}

const SIMPLIFY: &str = "ECMA.Eval.Symbolic.two_units_fit,
        ECMA.Eval.Symbolic.zero_ordinal, ECMA.Eval.Symbolic.zero_before, ECMA.Eval.Symbolic.zero_isInteger,
        ECMA.Eval.right, ECMA.Eval.seq,
        ECMA.short, ECMA.truthy_eq, ECMA.binary, ECMA.unary, ECMA.bigOp, ECMA.strict, Bool.beq_eq_decide_eq, Bool.eq_not, Bool.not_eq,
        ECMA.Proc.enter, ECMA.parameters, ECMA.Env.push, List.lookup, ECMA.resolve, ECMA.findProc,
        ECMA.observe, ECMA.Allowed, Term.execute, Outcome.observe, jsProgram, guard, BigDivision.quot, BigDivision.rem, ECMA.numberOp, ECMA.number?, ECMA.textOp, ECMA.loose, ECMA.typeName";
impl Plan {
    pub(super) fn consequences(
        &self,
        code: &mut String,
        audits: &mut Vec<String>,
        program: &Program,
        hints: &[String],
        unique: Option<&Check>,
        total: Option<&Check>,
    ) -> Result<()> {
        let mut bad = None;
        for (i, (hint, (_, task))) in hints.iter().zip(&program.claims).enumerate() {
            if hint == "ok" {
                continue;
            }
            let evidence = match task {
                Obligation::Guard(id) => {
                    writeln!(
                        code,
                        "theorem runtime_cause{i} :
    ∃ tag b, ECMA.GuardCounterexample jsProgram sourceText declarations {id} tag b :=
  ⟨_, _, ECMA.Guard.counterexample runtime{id} source_cause{i}⟩"
                    )?;
                    "obtain ⟨_, _, bad⟩"
                }
                Obligation::Function {
                    implementation,
                    contract,
                    ..
                } => {
                    if projection(hint) {
                        writeln!(code, "theorem runtime_cause{i} :
    ∃ args, ECMA.ReturnMismatch jsProgram sourceText declarations {implementation} {contract} args :=
  ⟨_, ECMA.projection_mismatch (p := jsProgram) (f := jsProgram[{implementation}]'(by decide))
    source_cause{i} signature{i}.1 (by rfl') (by rfl') (by rfl')⟩")?;
                        "obtain ⟨_, bad⟩"
                    } else {
                        writeln!(code, "theorem runtime_cause{i} :
    ∃ args verdict, ECMA.Counterexample jsProgram sourceText declarations {implementation} {contract} args verdict :=
  ⟨_, _, ECMA.Function.counterexample runtime{implementation} runtime{contract} source_cause{i}⟩")?;
                        "obtain ⟨_, _, bad⟩"
                    }
                }
            };
            audits.push(format!("runtime_cause{i}"));
            writeln!(
            code,
            "theorem runtime_failure{i} : ¬ ECMA.TypedProgram jsProgram sourceText declarations := by
  {evidence} := runtime_cause{i}
  exact bad.refutes (by decide +kernel)"
        )?;
            audits.push(format!("runtime_failure{i}"));
            bad.get_or_insert(i);
        }
        if let Some(i) = bad {
            writeln!(code, "theorem runtime_refuted : ¬ ECMA.TypedProgram jsProgram sourceText declarations := runtime_failure{i}")?;
            audits.push("runtime_refuted".into());
        } else {
            code.push_str("theorem runtime_typed : ECMA.TypedProgram jsProgram sourceText declarations :=
  runtime_matches.typed source_typed
theorem runtime_each {i : Nat} {f : ECMA.Proc} (found : jsProgram[i]? = some f) :
    ∃ d t, declarations[i]? = some d ∧ d.id = i ∧ d.name = f.name ∧ d.parameters = f.params ∧
      t ∈ Source.tasks declarations ∧ i ∈ Coverage.slots t ∧ ECMA.Law jsProgram sourceText declarations t ∧
      ∀ u ∈ Source.tasks declarations, i ∈ Coverage.slots u → t = u :=
  runtime_typed.each found
theorem runtime_results {i j : Nat} (member : Coverage.Task.pair i j ∈ Source.tasks declarations) :
    ∃ ps k, Source.Scalar.signatureOf sourceText declarations i = some (ps, k) ∧
      Source.Scalar.signatureOf sourceText declarations j = some (ps ++ [k], .bool) ∧
      (∃ args, Source.Scalar.Inputs ps args) ∧ ∀ args, Source.Scalar.Inputs ps args →
        ∃ v, Source.Scalar.Inputs [k] [v] ∧ Source.Scalar.Returns sourceText declarations i j args v ∧
          ECMA.Returns jsProgram i j args v :=
  runtime_matches.results source_typed member\n");
            audits.extend([
                "runtime_typed".into(),
                "runtime_each".into(),
                "runtime_results".into(),
            ]);
            if program.recursive.is_empty() {
                self.clients(code, audits);
            } else {
                recursion::clients(code, audits, self.project);
            }
            contracts(code, audits, program, unique, total)?;
        }
        Ok(())
    }

    fn clients(&self, code: &mut String, audits: &mut Vec<String>) {
        code.push_str(
            "theorem runtime_clients {output : Source.Scalar.Kind} {c : Source.Client}
    (typed : Source.Client.Typed programVersion output c) :
    ECMA.runPublic jsProgram ",
        );
        if self.project {
            code.push_str("projectEntry (ECMA.resultKind programVersion) c =
      Source.Project.runPublic projectModules projectEntry c :=
  runtime_matches.project_eq source_typed runtime_bound runtime_read project_emission project_checked typed\n");
        } else {
            code.push_str(
                "[] (ECMA.resultKind programVersion) c =
      Source.JavaScript.runPublic programVersion emittedText c :=
  runtime_matches.file_eq source_typed runtime_bound runtime_read javascript_agrees typed\n",
            );
        }
        audits.push("runtime_clients".into());
    }
}

fn contracts(
    code: &mut String,
    audits: &mut Vec<String>,
    program: &Program,
    unique: Option<&Check>,
    total: Option<&Check>,
) -> Result<()> {
    if unique.is_some_and(Check::proved) {
        code.push_str("theorem runtime_exact {i j : Nat} {ps : List Source.Scalar.Kind} {k : Source.Scalar.Kind}
    {args : List Source.Scalar.Datum}
    (member : Coverage.Task.pair i j ∈ Source.tasks declarations)
    (body : Source.Scalar.signatureOf sourceText declarations i = some (ps,k))
    (valid : Source.Scalar.Inputs ps args) :
    ∃ v, Source.Scalar.Inputs [k] [v] ∧ ECMA.Returns jsProgram i j args v ∧
      ∀ w, Source.Scalar.Inputs [k] [w] →
        (ECMA.Responds jsProgram j (args ++ [w]) (.ok (.bool true)) ↔ v = w) :=
  runtime_matches.exact_result source_unique member body valid\n");
        audits.push("runtime_exact".into());
    }
    if total.is_some_and(Check::proved) {
        code.push_str(
            "theorem runtime_total {d : Coverage.Decl} (member : d ∈ declarations) :
    ECMA.DeclarationTotal jsProgram sourceText declarations d :=
  runtime_matches.each source_total member\n",
        );
        audits.push("runtime_total".into());
        if unique.is_some_and(Check::proved) {
            code.push_str("theorem runtime_decision {i j : Nat} {ps : List Source.Scalar.Kind} {k : Source.Scalar.Kind}
    {args : List Source.Scalar.Datum}
    (member : Coverage.Task.pair i j ∈ Source.tasks declarations)
    (body : Source.Scalar.signatureOf sourceText declarations i = some (ps,k))
    (valid : Source.Scalar.Inputs ps args) :
    ∃ vs x, args.mapM ECMA.value = some vs ∧ ECMA.Applies jsProgram i vs (.ok x) ∧
      ∀ w, Source.Scalar.Inputs [k] [w] → ∃ y, ECMA.value w = some y ∧
        ∀ b, (ECMA.Applies jsProgram j (vs ++ [y]) (.ok (.bool b)) ↔ (b = true ↔ x = y)) :=
  runtime_matches.js_decision source_unique source_total member body valid\n");
            audits.push("runtime_decision".into());
        }
    }
    for (i, (_, task)) in program.claims.iter().enumerate() {
        let Obligation::Function {
            implementation,
            contract,
            ..
        } = task
        else {
            continue;
        };
        if unique.is_some_and(|check| check.refuted(i)) {
            writeln!(
                code,
                "theorem runtime_ambiguous{i} :
    ¬ ECMA.SingleValued jsProgram sourceText declarations {implementation} {contract} ∧
    ∃ vs x y, x ≠ y ∧ ECMA.Applies jsProgram {contract} (vs ++ [x]) (.ok (.bool true)) ∧
      ECMA.Applies jsProgram {contract} (vs ++ [y]) (.ok (.bool true)) := by
  obtain ⟨bad, vs, x, y, _, _, _, distinct, left, right⟩ :=
    runtime_matches.ambiguous (by decide +kernel) ambiguous{i}
  exact ⟨bad, vs, x, y, distinct, left, right⟩"
            )?;
            audits.push(format!("runtime_ambiguous{i}"));
        }
        if total.is_some_and(|check| check.refuted(i)) {
            writeln!(code,"theorem runtime_post_fault{i} :
    ¬ ECMA.TotalPost jsProgram sourceText declarations {contract} ∧
    ∃ args, ECMA.Responds jsProgram {contract} args (.error .rangeError) := by
  obtain ⟨_, thrown, bad⟩ := runtime_matches.post_fault (i := {implementation}) (by decide +kernel) partialPost{i}
  exact ⟨bad, _, thrown⟩")?;
            audits.push(format!("runtime_post_fault{i}"));
        }
    }
    Ok(())
}

pub(super) fn purity(code: &mut String, audits: &mut Vec<String>, program: &Program) -> Result<()> {
    let (mode, bound) = if program.recursive.is_empty() {
        ("ECMA.Purity", ", runtime_bound")
    } else {
        ("ECMA.Purity.Recursive", "")
    };
    writeln!(
        code,
        "theorem runtime_isolated : ECMA.Purity.Isolated jsProgram := by decide +kernel
theorem runtime_pure : {mode}.Certified jsProgram :=
  ⟨runtime_closed, runtime_scope, runtime_isolated{bound}⟩"
    )?;
    code.push_str(
        "theorem runtime_no_access {f : ECMA.Proc} {vs : List Value} {s : ECMA.State}
    (member : f ∈ jsProgram) (visit : ECMA.Scope.Visited jsProgram f vs s) :
    ECMA.Purity.external jsProgram s = false :=
  ECMA.Purity.no_access runtime_closed runtime_scope runtime_isolated member visit
theorem runtime_unchanged {σ : Type} {f : ECMA.Proc} (member : f ∈ jsProgram)
    (vs : List Value) (host : ECMA.Purity.Host σ) (w : σ) (fuel : Nat) :
    ECMA.Purity.execute jsProgram host fuel (ECMA.start f vs) w =
      (ECMA.run jsProgram fuel (ECMA.start f vs), w, []) :=
  ECMA.Purity.isolated runtime_closed runtime_scope runtime_isolated member vs host w fuel
",
    );
    writeln!(
        code,
        "theorem runtime_always {{i : Nat}} {{vs : List Value}} {{c : ECMA.Completion}} :
    {mode}.Always jsProgram i vs c ↔ ECMA.Applies jsProgram i vs c :=
  runtime_pure.always"
    )?;
    audits.extend(
        ["isolated", "pure", "no_access", "unchanged", "always"]
            .map(|name| format!("runtime_{name}")),
    );
    Ok(())
}

pub(super) fn pure_results(
    code: &mut String,
    audits: &mut Vec<String>,
    program: &Program,
) -> Result<()> {
    let mode = if program.recursive.is_empty() {
        "ECMA.Purity"
    } else {
        "ECMA.Purity.Recursive"
    };
    writeln!(
        code,
        "theorem runtime_pure_results {{task : Coverage.Task}}
    (member : task ∈ Source.tasks declarations) :
    {mode}.Satisfies jsProgram sourceText declarations task :=
  runtime_pure.satisfies runtime_typed member"
    )?;
    if !program.recursive.is_empty() {
        recursion::client_effects(code, audits);
    }
    audits.push("runtime_pure_results".into());
    Ok(())
}
