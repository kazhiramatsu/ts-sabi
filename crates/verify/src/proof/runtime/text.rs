//! The string receiver check is local to the typed execution. Every
//! reached length or index dispatch must be justified, including in a contract.
use super::{Result, Rules};
use std::fmt::Write;

pub(super) const TEXT: Rules = Rules {
    scope: "ECMA.Purity.Text",
    red: "ECMA.Purity.Text.red",
    prefix: "checked_text",
    extra: ", ECMA.Purity.Text.Symbolic.enter, ECMA.Purity.Text.Symbolic.lit, ECMA.Purity.Text.Symbolic.get,
        ECMA.Purity.Text.Symbolic.una, ECMA.Purity.Text.Symbolic.bin, ECMA.Purity.Text.Symbolic.cond,
        ECMA.Purity.Text.Symbolic.bind, ECMA.Purity.Text.Symbolic.prim, ECMA.Purity.Text.Symbolic.call,
        ECMA.Purity.Text.Symbolic.nil, ECMA.Purity.Text.Symbolic.cons,
        ECMA.Purity.Text.permitted, ECMA.Purity.Text.dispatch, ECMA.Purity.localOp",
};

pub(super) fn forget(
    code: &mut String,
    audits: &mut Vec<String>,
    id: usize,
    kind: &str,
) -> Result<()> {
    writeln!(
        code,
        "theorem runtime{id} : ECMA.{kind} jsProgram sourceText declarations {id} :=
  checked_text{id}.forget"
    )?;
    audits.push(format!("checked_text{id}"));
    Ok(())
}

pub(super) fn follows(code: &mut String, audits: &mut Vec<String>, followed: &str) -> Result<()> {
    writeln!(code, "theorem text_follows : ECMA.Purity.Text.Follows jsProgram sourceText declarations (Source.tasks declarations) := by
  rw [pairing]
  exact ⟨{followed}trivial⟩
theorem runtime_matches : ECMA.Matches jsProgram sourceText declarations :=
  ⟨canonical, by decide +kernel, text_follows.forget⟩
theorem text_approved : ECMA.Purity.Text.Approved jsProgram := by decide +kernel
theorem text_certified : ECMA.Purity.Text.Certified jsProgram :=
  ⟨runtime_closed, runtime_scope, text_approved, runtime_bound⟩
theorem text_inputs {{i j slot : Nat}} {{ps : List Source.Scalar.Kind}} {{k : Source.Scalar.Kind}}
    {{args : List Source.Scalar.Datum}}
    (member : Coverage.Task.pair i j ∈ Source.tasks declarations)
    (which : slot = i ∨ slot = j)
    (sig : Source.Scalar.signatureOf sourceText declarations slot = some (ps,k))
    (valid : Source.Scalar.Inputs ps args) :
    ∃ vs result c, args.mapM ECMA.value = some vs ∧
      Source.Scalar.invoke sourceText declarations slot args = some result ∧ ECMA.completion result = some c ∧
      ECMA.Purity.Text.Always jsProgram slot vs c := by
  have checked := ECMA.Purity.Text.follows_iff.mp text_follows _ member
  rcases which with rfl | rfl
  · exact text_certified.function checked.1 sig valid
  · exact text_certified.function checked.2 sig valid")?;
    code.push_str("theorem text_receiver {i : Nat} {f : ECMA.Proc} {vs done : List Value} {c : ECMA.Completion}
    {ρ : ECMA.Env} {k : ECMA.Stack} (slot : jsProgram[i]? = some f)
    (ran : ECMA.Purity.Text.Always jsProgram i vs c)
    (path : ECMA.Scope.Visited jsProgram f vs (.args ρ (.prim .length) done [] k)) :
    ∃ units, done = [.str units] :=
  (ran.trace slot).receiver path
theorem text_index {i : Nat} {f : ECMA.Proc} {vs done : List Value} {c : ECMA.Completion}
    {ρ : ECMA.Env} {k : ECMA.Stack} (slot : jsProgram[i]? = some f)
    (ran : ECMA.Purity.Text.Always jsProgram i vs c)
    (path : ECMA.Scope.Visited jsProgram f vs (.args ρ (.prim .textIndex) done [] k)) :
    ∃ key units j, done = [key,.str units] ∧ ECMA.Purity.Text.Index key j ∧ j < units.length :=
  (ran.trace slot).indexed path
theorem text_unchanged {i : Nat} {f : ECMA.Proc} {vs : List Value} {c : ECMA.Completion}
    (slot : jsProgram[i]? = some f) (ran : ECMA.Purity.Text.Always jsProgram i vs c)
    {σ : Type} (host : ECMA.Purity.Host σ) (w : σ) (fuel : Nat) :
    ECMA.Purity.Text.execute jsProgram host fuel (ECMA.start f vs) w =
      (ECMA.run jsProgram fuel (ECMA.start f vs), w, []) :=
  (ran.trace slot).unchanged host w fuel
end\n");
    audits.extend(
        [
            "follows",
            "approved",
            "certified",
            "inputs",
            "receiver",
            "index",
            "unchanged",
        ]
        .map(|t| format!("text_{t}")),
    );
    Ok(())
}

pub(in crate::proof) fn results(code: &mut String, audits: &mut Vec<String>) {
    code.push_str(
        "theorem text_results {task : Coverage.Task} (member : task ∈ Source.tasks declarations) :
    ECMA.Purity.Text.Satisfies jsProgram sourceText declarations task :=
  text_certified.satisfies text_follows runtime_typed member\n",
    );
    audits.push("text_results".into());
}
