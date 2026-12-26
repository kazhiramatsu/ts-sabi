import ProjectJavaScript

/- Execute the definitions read back from the emitted modules. The source
   declarations give the calling convention, variable types and contracts.
   Every executable expression is supplied by the emitted library. -/
namespace Source.Project
open Primitive Coverage Scalar

def invokeEmitted (ms outputs : List Module) (id : Nat) (args : List Datum) :
    Option (Except Fault Datum) := do
  let fs ← emittedLibrary ms outputs
  let ds := declarations ms
  let f ← functionAt fs ds id
  let d ← ds.find? (fun d => d.id == id)
  let body ← f.build fs ds d.name args
  some (body.observe ())

def predicateEmitted (ms outputs : List Module) (id : Nat) : Option Predicate := do
  let fs ← emittedLibrary ms outputs
  let slot ← fs[id]?
  slot.2

def ReturnsEmitted (ms outputs : List Module) (i j : Nat) (args : List Datum) (v : Datum) :=
  invokeEmitted ms outputs i args = some (.ok v) ∧
    invokeEmitted ms outputs j (args ++ [v]) = some (.ok (.bool true))

def EmittedLaw (ms outputs : List Module) : Task → Prop
  | .guard i => ∃ p, predicateEmitted ms outputs i = some p ∧ ValidGuard p
  | .pair i j => ∃ ps k, signatureOf ms i = some (ps, k) ∧
      signatureOf ms j = some (ps ++ [k], .bool) ∧
      ∀ args, Inputs ps args → ∃ v, ReturnsEmitted ms outputs i j args v

def EmittedCorrect (ms outputs : List Module) (entry : List Nat) : Prop :=
  Emission ms outputs ∧ Checked ms entry (assemble ms) (declarations ms) ∧
    Covered (declarations ms) (tasks (declarations ms)) ∧
    ∀ t ∈ tasks (declarations ms), EmittedLaw ms outputs t

def EmittedTyped (ms outputs : List Module) (entry : List Nat) : Prop :=
  EmittedCorrect ms outputs entry ∧ ∀ i j, Task.pair i j ∈ tasks (declarations ms) →
    ∃ ps k, signatureOf ms i = some (ps, k) ∧ (∃ args, Inputs ps args) ∧
      ∀ args, Inputs ps args → ∃ v, Inputs [k] [v] ∧ ReturnsEmitted ms outputs i j args v ∧
        ∀ w, invokeEmitted ms outputs i args = some (.ok w) → v = w

variable {ms outputs : List Module} {entry text : List Nat} {ds : List Decl} {i j : Nat}

theorem Emission.invoke_eq (h : Emission ms outputs) (id : Nat) (args : List Datum) :
    invokeEmitted ms outputs id args = invoke ms id args := by
  unfold invokeEmitted invoke library
  rw [h.library_eq]

theorem Emission.predicate_eq (h : Emission ms outputs) (id : Nat) :
    predicateEmitted ms outputs id = predicateAt ms id := by
  unfold predicateEmitted predicateAt library
  rw [h.library_eq]

theorem Emission.returns_iff (h : Emission ms outputs) {args : List Datum} {v : Datum} :
    ReturnsEmitted ms outputs i j args v ↔ Returns ms i j args v := by
  simp only [ReturnsEmitted, Returns, h.invoke_eq]

theorem Emission.law_iff (h : Emission ms outputs) (t : Task) :
    EmittedLaw ms outputs t ↔ Law ms t := by
  cases t <;> simp only [EmittedLaw, Law, h.predicate_eq, h.returns_iff]

theorem Emission.correct_iff (h : Emission ms outputs) :
    EmittedCorrect ms outputs entry ↔ ProgramCorrect ms entry := by
  simp only [EmittedCorrect, ProgramCorrect, h.law_iff, h, true_and]

theorem Emission.typed_iff (h : Emission ms outputs) :
    EmittedTyped ms outputs entry ↔ TypedProgram ms entry := by
  simp only [EmittedTyped, TypedProgram, h.correct_iff, h.returns_iff, h.invoke_eq]

theorem Emission.exact_decision (h : Emission ms outputs) (ok : Checked ms entry text ds)
    (unique : UniquelySpecified text) (total : TotalSpecifications text)
    (mem : Task.pair i j ∈ tasks (declarations ms))
    {ps : List Kind} {k : Kind} {args : List Datum}
    (sig : signatureOf ms i = some (ps, k)) (valid : Inputs ps args) :
    ∃ v, Inputs [k] [v] ∧ ReturnsEmitted ms outputs i j args v ∧
      ∀ w, Inputs [k] [w] → ∀ b,
        (invokeEmitted ms outputs j (args ++ [w]) = some (.ok (.bool b)) ↔ (b = true ↔ v = w)) := by
  simpa only [h.invoke_eq, h.returns_iff] using ok.exact_decision unique total mem sig valid

end Source.Project
