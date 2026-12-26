//! Verify source and output against the same ordered sequence of property
//! updates. The executable object semantics discharges the frame condition
//! even when both receivers designate one object.
use super::{certify, probe, Report};
use crate::proof::{encode_text, guard_tactic, library, runtime::plan::Reader, Model, Result};
use std::fmt::Write;
use std::path::Path;

struct Suggestion {
    file: String,
    rejected: Option<(bool, i64, i64, i64)>,
}

fn parse(output: &str, name: &str) -> Result<Suggestion> {
    let mut lines = output.lines();
    let first = lines
        .next()
        .and_then(|line| line.strip_prefix("heap "))
        .ok_or("missing heap proposal")?;
    if first == "unsupported" {
        return Err("expected a Cell.balance operation and its specification".into());
    }
    let mut r = Reader::record(first);
    if r.display_name()? != name {
        return Err("heap function name differs from compiler parse".into());
    }
    for _ in 0..3 {
        r.out.push_str(", ");
        r.ident(false)?;
    }
    let count = r.index()?;
    if count == 0 {
        return Err("empty heap operation".into());
    }
    r.out.push_str(", ");
    r.list(count, |r| {
        let action = match r.index()? {
            0 => ".addLeft",
            1 => ".subLeft",
            2 => ".addRight",
            3 => ".subRight",
            _ => return Err("unknown heap operation".into()),
        };
        r.out.push_str(action);
        Ok(())
    })?;
    r.out.push_str(", ");
    r.list(6, |r| r.ident(false))?;
    r.out.push_str(", ");
    r.expr(128)?;
    let rejected = if let Some(line) = lines.next() {
        let tokens: Vec<_> = line.split(' ').collect();
        let ["rejected", same @ ("0" | "1"), n, x, y] = tokens.as_slice() else {
            return Err("invalid heap witness".into());
        };
        let integer = |token: &str| -> Result<i64> {
            let v = token.parse::<i64>()?;
            if v.to_string() != token {
                return Err("noncanonical heap witness".into());
            }
            Ok(v)
        };
        let (same, n, x, y) = (*same == "1", integer(n)?, integer(x)?, integer(y)?);
        if same && x != y {
            return Err("one object cannot have two initial balances".into());
        }
        Some((same, n, x, y))
    } else {
        None
    };
    if lines.next().is_some() {
        return Err("extra heap search output".into());
    }
    Ok(Suggestion {
        file: r.finish()?,
        rejected,
    })
}

const SIMPLIFY: &str = "File.probe, heapFile, advance, Change.update, File.test, File.postLocals,
    ECMA.parameters, ECMA.Effect.evaluate, ECMA.Effect.environment, ECMA.Eval.expr,
    ECMA.Eval.right, ECMA.Eval.seq, ECMA.short, ECMA.binary, ECMA.strict, ECMA.truthy,
    List.lookup, ECMA.bigOp, Bool.beq_eq_decide_eq";

pub(crate) fn verify(
    work: &Path,
    source: &str,
    js: &str,
    name: &str,
    format: Model,
) -> Result<Report> {
    let mut code = library::operation(format, library::HEAP)?;
    code.push_str("\nopen Primitive\nset_option linter.unusedVariables false\n");
    encode_text(&mut code, "sourceText", source)?;
    encode_text(&mut code, "emittedText", js)?;
    let data = probe(
        work,
        &code,
        format,
        "EffectHeapSearch",
        "#eval ECMA.Effect.Heap.suggest (ECMA.Effect.Heap.readTS sourceText)\n",
    )?;
    let suggestion = parse(&data, name)?;
    guard_tactic(&mut code, format)?;
    writeln!(code, "
section
open ECMA.Effect.Heap
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
def heapFile : File := {}
theorem heap_source : readTS sourceText = some heapFile := by rfl'
theorem heap_emission : readJS emittedText = some heapFile := by rfl'
theorem heap_corresponds : Corresponds sourceText emittedText heapFile := ⟨heap_source, heap_emission⟩
theorem heap_runs (name : ECMA.Ident) (h : Memory) (l r : Location) (n : Int) :
    runFile (readTS sourceText) name h l r n = runFile (readJS emittedText) name h l r n :=
  heap_corresponds.run_eq name h l r n", suggestion.file)?;
    let mut names = [
        "heap_source",
        "heap_emission",
        "heap_corresponds",
        "heap_runs",
    ]
    .map(str::to_owned)
    .to_vec();
    let message = if let Some((same, n, x, y)) = suggestion.rejected {
        writeln!(
            code,
            "theorem heap_witness :
    heapFile.probe {same} ({n}) ({x}) ({y}) = some (.ok (.bool false)) := by rfl'
theorem heap_refuted : ¬ ProgramCorrect sourceText emittedText :=
  heap_corresponds.refuted {same} ({n}) ({x}) ({y}) (by decide +kernel) heap_witness"
        )?;
        names.extend(["heap_witness".into(), "heap_refuted".into()]);
        format!("{name}: refuted (same={same}, amount={n}n, oldLeft={x}n, oldRight={y}n)")
    } else {
        writeln!(
            code,
            "theorem heap_correct : Correct heapFile := by
  apply (File.correct_iff _).mpr
  constructor <;> intros <;> simp [{SIMPLIFY}] <;>
    (repeat' (split_guard <;> simp [*, {SIMPLIFY}])) <;> grind
theorem heap_program : ProgramCorrect sourceText emittedText :=
  heap_corresponds.correct.mpr heap_correct
theorem heap_call {{h : Memory}} {{l r : Location}} (n : Int)
    (left : balance l ∈ h.own) (right : balance r ∈ h.own) :
    ∃ out, runFile (readTS sourceText) heapFile.name h l r n = some out ∧
      runFile (readJS emittedText) heapFile.name h l r n = some out ∧
      Runs (heapFile.args n) h (heapFile.body l r) out ∧ out.result = .ok .undef ∧
      Verified heapFile h l r n out ∧ replay h out.writes = some out.heap ∧
      ∀ p, p ≠ balance l → p ≠ balance r → out.heap.read p = h.read p :=
  heap_corresponds.call heap_correct n left right
open ECMA.Objects.Balance
theorem heap_properties {{s : ECMA.Objects.Heap}} {{l r : Location}} {{x y : Int}}
    (hooks : ECMA.Objects.Hooks) (n : Int) (left : Has s l x) (right : Has s r y) :
    ∃ t events after, ECMA.Objects.Balance.run hooks l r n heapFile.code s =
        some ⟨t, .ok .undef, events⟩ ∧
      Visible t l r after ∧ heapFile.test (l == r) n x y after = some (.ok (.bool true)) ∧
      Frame l r s t ∧ Writes l r heapFile.code events :=
  ECMA.Objects.Balance.verified heap_correct hooks n left right"
        )?;
        names.extend(
            [
                "heap_correct",
                "heap_program",
                "heap_call",
                "heap_properties",
            ]
            .map(str::to_owned),
        );
        format!("{name}: proved for every amount and initial balance, with shared and distinct receivers")
    };
    code.push_str("end\n");
    certify(
        work,
        code,
        &names,
        vec![message],
        usize::from(suggestion.rejected.is_some()),
    )
}
