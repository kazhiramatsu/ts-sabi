//! Attach an independent read of the emitted ES module to the proof.
use super::{encode_text, Result};

pub(super) fn correspondence(code: &mut String, audits: &mut Vec<String>, js: &str) -> Result<()> {
    encode_text(code, "emittedText", js)?;
    // One kernel computation lets the source and emitted checks share
    // reductions of the two readers. Keep the individual conclusions and
    // their audits for callers that use them independently.
    code.push_str(
        "theorem module_readings :
    Source.Scalar.library sourceText declarations = some functions ∧
    Source.JavaScript.bindings emittedText = Source.JavaScript.expectedBindings sourceText ∧
    Source.JavaScript.library sourceText emittedText declarations = some functions := by decide +kernel
theorem source_library : Source.Scalar.library sourceText declarations = some functions :=
  module_readings.1
theorem javascript_bindings : Source.JavaScript.bindings emittedText =
    Source.JavaScript.expectedBindings sourceText := module_readings.2.1
theorem javascript_library : Source.JavaScript.library sourceText emittedText declarations =
    some functions := module_readings.2.2
theorem javascript_agrees : Source.JavaScript.Agrees sourceText emittedText declarations :=
  ⟨canonical, javascript_bindings,
    ⟨functions, source_library, javascript_library, by decide +kernel⟩, by decide +kernel⟩
theorem javascript_invocation (id : Nat) (args : List Source.Scalar.Datum) :
    Source.JavaScript.invoke sourceText emittedText declarations id args =
      Source.Scalar.invoke sourceText declarations id args :=
  javascript_agrees.invoke_eq id args
theorem javascript_verdict (i j : Nat) (args : List Source.Scalar.Datum) :
    Source.JavaScript.judge sourceText emittedText declarations i j args =
      Source.Scalar.judge sourceText declarations i j args :=
  javascript_agrees.judge_eq i j args\n",
    );
    audits.extend([
        "module_readings".into(),
        "javascript_bindings".into(),
        "javascript_library".into(),
        "javascript_agrees".into(),
        "javascript_invocation".into(),
        "javascript_verdict".into(),
    ]);
    Ok(())
}

pub(super) fn consequences(
    code: &mut String,
    audits: &mut Vec<String>,
    correct: bool,
    unique: bool,
    total: bool,
) {
    if !correct {
        code.push_str(
            "theorem javascript_refuted :
    ¬ Source.JavaScript.ProgramCorrect sourceText emittedText declarations :=
  fun h => source_refuted (javascript_agrees.correct_iff.mp h)\n",
        );
        audits.push("javascript_refuted".into());
        return;
    }
    code.push_str(
        "theorem javascript_correct :
    Source.JavaScript.ProgramCorrect sourceText emittedText declarations :=
  javascript_agrees.correct_iff.mpr source_correct
theorem javascript_typed :
    Source.JavaScript.TypedProgram sourceText emittedText declarations :=
  javascript_agrees.typed source_typed\n",
    );
    audits.extend(["javascript_correct".into(), "javascript_typed".into()]);
    clients(code, audits, unique);
    if unique {
        code.push_str("theorem javascript_exact {i j : Nat} (pair : Coverage.Task.pair i j ∈ Source.tasks declarations)
    {ps : List Source.Scalar.Kind} {k : Source.Scalar.Kind} {args : List Source.Scalar.Datum}
    (sig : Source.JavaScript.signatureOf sourceText emittedText declarations i = some (ps, k))
    (valid : Source.Scalar.Inputs ps args) :
    ∃ v, Source.Scalar.Inputs [k] [v] ∧
      Source.JavaScript.Returns sourceText emittedText declarations i j args v ∧
      ∀ w, Source.Scalar.Inputs [k] [w] →
        (Source.JavaScript.invoke sourceText emittedText declarations j (args ++ [w]) =
          some (.ok (.bool true)) ↔ v = w) := by
  rw [javascript_agrees.signature_eq] at sig
  simpa only [javascript_agrees.returns_iff, javascript_invocation, Source.Scalar.Allows] using
    source_exact pair ps k sig args valid\n");
        audits.push("javascript_exact".into());
    }
    if total {
        code.push_str(
            "theorem javascript_callable {d : Coverage.Decl} (member : d ∈ declarations) :
    Source.JavaScript.DeclarationTotal sourceText emittedText declarations d :=
  javascript_agrees.each source_total d member\n",
        );
        audits.push("javascript_callable".into());
    }
    if unique && total {
        code.push_str(
            "theorem javascript_decision {i j : Nat} {ps : List Source.Scalar.Kind}
    {k : Source.Scalar.Kind} {args : List Source.Scalar.Datum}
    (pair : Coverage.Task.pair i j ∈ Source.tasks declarations)
    (sig : Source.JavaScript.signatureOf sourceText emittedText declarations i = some (ps, k))
    (valid : Source.Scalar.Inputs ps args) :
    ∃ v, Source.Scalar.Inputs [k] [v] ∧
      Source.JavaScript.Returns sourceText emittedText declarations i j args v ∧
      ∀ w, Source.Scalar.Inputs [k] [w] → ∀ b,
        (Source.JavaScript.invoke sourceText emittedText declarations j (args ++ [w]) =
          some (.ok (.bool b)) ↔ (b = true ↔ v = w)) :=
  javascript_agrees.exact_decision source_unique source_total pair sig valid\n",
        );
        audits.push("javascript_decision".into());
    }
}

fn clients(code: &mut String, audits: &mut Vec<String>, unique: bool) {
    code.push_str("theorem javascript_clients {output : Source.Scalar.Kind} {c : Source.Client}
    (typed : Source.Client.Typed programVersion output c) :
    ∃ events result, Source.JavaScript.run programVersion emittedText c = some (events, result) ∧
      Source.Scalar.Inputs [output] [result] ∧ Source.Client.Trace programVersion c events result ∧
      Source.Client.Native events result :=
  javascript_agrees.clients source_typed typed
theorem javascript_public {c : Source.Client} {events : Source.Client.History}
    {result : Source.Scalar.Datum} :
    Source.JavaScript.runPublic programVersion emittedText c = some (events, result) ↔
      Source.Client.run programVersion c = some (events, result) ∧ Source.JavaScript.Public sourceText events :=
  javascript_agrees.public_iff
theorem javascript_property {output : Source.Scalar.Kind} {c : Source.Client}
    {goal : Source.Client.Property}
    (proof : Source.Client.Ensures programVersion output c
      fun vs x => Source.JavaScript.Public sourceText vs ∧ goal vs x) :
    ∃ vs x, Source.JavaScript.runPublic programVersion emittedText c = some (vs, x) ∧
      Source.Scalar.Inputs [output] [x] ∧ goal vs x :=
  javascript_agrees.public_property source_typed proof\n");
    audits.extend([
        "javascript_clients".into(),
        "javascript_public".into(),
        "javascript_property".into(),
    ]);
    if unique {
        code.push_str("theorem javascript_public_exact {output : Source.Scalar.Kind} {c : Source.Client}
    {events : Source.Client.History} {result : Source.Scalar.Datum}
    (typed : Source.Client.Typed programVersion output c) :
    Source.JavaScript.runPublic programVersion emittedText c = some (events, result) ↔
      Source.Client.Trace programVersion c events result ∧ Source.JavaScript.Public sourceText events :=
  javascript_agrees.public_exact source_unique typed\n");
        audits.push("javascript_public_exact".into());
    }
}
