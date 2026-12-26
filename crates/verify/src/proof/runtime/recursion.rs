//! Input-dependent depth for decreasing bigint recursion. A single
//! closed-form program cost would have to bound every possible bigint.
use super::{Program, Result, SIMPLIFY};
use std::fmt::Write;

pub(super) fn correspondence(
    code: &mut String,
    audits: &mut Vec<String>,
    program: &Program,
) -> Result<()> {
    code.push_str(
        "theorem runtime_eventually {s : ECMA.State} {c : ECMA.Completion}
    (done : ECMA.Red jsProgram s c) :
    ∃ limit, ∀ fuel ≥ limit, ECMA.run jsProgram fuel s = .done c :=
  done.eventually
theorem runtime_evaluator {f : ECMA.Proc} {vs : List Value} {c : ECMA.Completion} :
    ECMA.Red jsProgram (ECMA.start f vs) c ↔
      ∃ depth, ECMA.Eval.eval jsProgram depth f vs = some c :=
  ECMA.Eval.eval_iff\n",
    );
    audits.extend(["runtime_eventually".into(), "runtime_evaluator".into()]);
    // Both countdown branches evaluate the same symbolic terms as an
    // ordinary procedure. Keep the unfold rules in sync with that path.
    let rules = format!("{SIMPLIFY}{}", super::ORDINARY.extra);
    // Establish every self-edge before checking callers, even when the
    // caller occurs first in the source. No recursive result is assumed.
    for id in &program.recursive {
        writeln!(
            code,
            "theorem runtime_countdown{id} (n : Int) :
    ECMA.Allowed (f{id} n).observe ∧
    ECMA.Eval.eval jsProgram (n.toNat+1) (jsProgram[{id}]'(by decide)) [.big n] =
      some (ECMA.observe Value.big (f{id} n).observe) := by
  refine ECMA.Recursion.countdown jsProgram _ base{id} recur{id} ?_ ?_ n
  · intro x0 le
    constructor
    · simp [{rules}] <;> grind
    intro h
    simp [*, {rules}] <;> grind
  · intro x0 pos previous safe
    cases previous with
    | mk value ok fault =>
      cases ok <;> simp [ECMA.Allowed, Outcome.observe] at safe
      all_goals
        constructor
        · simp [*, {rules}] <;> grind
        intro h self
        simp [jsProgram, ECMA.observe, Outcome.observe] at self
        simp [*, {rules}] <;> grind"
        )?;
        audits.push(format!("runtime_countdown{id}"));
    }
    Ok(())
}

pub(super) fn implementation(code: &mut String, task: usize, id: usize) -> Result<()> {
    writeln!(
        code,
        "theorem runtime{id} : ECMA.Function jsProgram sourceText declarations {id} := by
  apply ECMA.function signature{task}.1
  intro x0
  refine ECMA.mirrors_observed (wrap := Value.big) (vs := [Value.big x0])
    (interpret{id} x0) (by rfl') (fun _ => rfl) ?_ ?_
  · simpa only [Term.execute, lower{id}] using (runtime_countdown{id} x0).1
  · refine ⟨jsProgram[{id}]'(by decide), by rfl', by rfl', ECMA.Eval.red (n := x0.toNat+1) ?_⟩
    simpa only [Term.execute, lower{id}] using (runtime_countdown{id} x0).2"
    )?;
    Ok(())
}

pub(super) fn calls(
    code: &mut String,
    program: &Program,
    id: usize,
    cases: &str,
    simplify: &str,
    solve: &str,
) -> Result<()> {
    let mut safe = String::new();
    let mut results = String::new();
    let mut facts = String::new();
    let mut known = String::new();
    for dep in program.callees[&id].intersection(&program.recursive) {
        writeln!(
            safe,
            "    have safe{dep} := fun n => (runtime_countdown{dep} n).1"
        )?;
        writeln!(
            results,
            "    have prior{dep} := fun n => complete.known ((runtime_countdown{dep} n).2)"
        )?;
        write!(facts, " safe{dep}")?;
        write!(known, " prior{dep}")?;
    }
    writeln!(
        code,
        "  ·
{safe}    simp [ECMA.Allowed, Outcome.observe] at{facts}
    {cases}simp [*, {simplify}] <;> {solve}
  · refine ⟨jsProgram[{id}]'(by decide), by rfl', by rfl', ?_⟩
    apply ECMA.Recursion.body
    intro h complete
{results}    simp [jsProgram, ECMA.observe, Outcome.observe] at{known}
    {cases}simp [*, {simplify}] <;> {solve}"
    )?;
    Ok(())
}

pub(super) fn clients(code: &mut String, audits: &mut Vec<String>, project: bool) {
    code.push_str(
        "theorem runtime_clients {output : Source.Scalar.Kind} {c : Source.Client}
    (typed : Source.Client.Typed programVersion output c) :
    ∃ limit, ∀ fuel ≥ limit, ECMA.Recursion.runPublic jsProgram ",
    );
    if project {
        code.push_str("projectEntry (ECMA.resultKind programVersion) fuel c =
      Source.Project.runPublic projectModules projectEntry c :=
  ECMA.Recursion.project_eq runtime_matches source_typed runtime_read project_emission project_checked typed\n");
    } else {
        code.push_str(
            "[] (ECMA.resultKind programVersion) fuel c =
      Source.JavaScript.runPublic programVersion emittedText c :=
  ECMA.Recursion.file_eq runtime_matches source_typed runtime_read javascript_agrees typed\n",
        );
    }
    audits.push("runtime_clients".into());
}

pub(super) fn client_effects(code: &mut String, audits: &mut Vec<String>) {
    code.push_str(
        "theorem runtime_client_pure {file : ECMA.Ident} {fuel : Nat} {c : Source.Client}
    {events : Source.Client.History} {answer : Source.Scalar.Datum}
    (done : ECMA.Recursion.runPublic jsProgram file (ECMA.resultKind programVersion) fuel c =
      some (events, answer)) (step : Source.Request × Source.Scalar.Datum)
    (logged : step ∈ events) :
    ∃ f vs v, ECMA.findProc jsProgram file (Source.Project.requestName step.1) = some f ∧
      f.exported = true ∧ ECMA.arguments step.1 = some vs ∧ ECMA.value step.2 = some v ∧
      ∀ more ≥ fuel, ∀ {σ : Type} (host : ECMA.Purity.Host σ) (w : σ),
        ECMA.Purity.execute jsProgram host more (ECMA.start f vs) w = (.done (.ok v), w, []) :=
  ECMA.Recursion.runPublic_pure runtime_closed runtime_scope runtime_isolated done logged\n",
    );
    audits.push("runtime_client_pure".into());
}
