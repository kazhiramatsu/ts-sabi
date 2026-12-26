import ProjectVersion
import ProjectClientOutput

/- Check a migration against the executable bodies extracted from two
   complete sets of emitted modules. A dependency's exports are visible
   only to importers, not to the external client of either entry point. -/
namespace Source.Project
open Primitive Coverage Comparison Scalar Client

def emittedEntryExports := entryExportsBy (fun o => JavaScript.exportNames o.body)

def PreservesEmittedExports (outputs : List Module) (entry : List Nat)
    (targets : List Module) (other : List Nat) :=
  ∀ n ∈ emittedEntryExports outputs entry, n ∈ emittedEntryExports targets other

namespace Versions

def emitted (ms outputs : List Module) : Execution :=
  ⟨invokeEmitted ms outputs, predicateEmitted ms outputs⟩

def EmittedEquivalent (ms outputs : List Module) (entry : List Nat)
    (ns targets : List Module) (other : List Nat) :=
  EmittedTyped ms outputs entry ∧ EmittedTyped ns targets other ∧
    Matches (version ms) (version ns) (Same ms ns (emitted ms outputs) (emitted ns targets)) ∧
    Matches (version ns) (version ms) (Same ns ms (emitted ns targets) (emitted ms outputs))

def EmittedRefines (ms outputs : List Module) (entry : List Nat)
    (ns targets : List Module) (other : List Nat) :=
  EmittedTyped ms outputs entry ∧ EmittedTyped ns targets other ∧
    Matches (version ms) (version ns) (Retains ms ns (emitted ms outputs) (emitted ns targets))

def EmittedPublicEquivalent (ms outputs : List Module) (entry : List Nat)
    (ns targets : List Module) (other : List Nat) :=
  EmittedEquivalent ms outputs entry ns targets other ∧
    PreservesEmittedExports outputs entry targets other ∧
    PreservesEmittedExports targets other outputs entry

def EmittedPublicRefines (ms outputs : List Module) (entry : List Nat)
    (ns targets : List Module) (other : List Nat) :=
  EmittedRefines ms outputs entry ns targets other ∧
    PreservesEmittedExports outputs entry targets other

end Versions

variable {ms ns outputs targets : List Module} {entry other text next n : List Nat}
    {ds es : List Decl} {q : Request}

theorem exposedEmitted_iff :
    exposedEmitted outputs entry q = true ↔ requestName q ∈ emittedEntryExports outputs entry :=
  (exposedBy_iff _).trans (entryExportsBy_iff _).symm

theorem Emission.entry_name_iff (x : Emission ms outputs) :
    n ∈ emittedEntryExports outputs entry ↔ n ∈ entryExports ms entry := by
  have same := x.exposed_eq entry (.call n [])
  exact exposedEmitted_iff.symm.trans ((congrArg (· = true) same).to_iff.trans exposed_iff)

theorem Emission.exports_iff (x : Emission ms outputs) (z : Emission ns targets) :
    PreservesEmittedExports outputs entry targets other ↔ PreservesExports ms entry ns other := by
  simp only [PreservesEmittedExports, PreservesExports, x.entry_name_iff, z.entry_name_iff]

theorem Emission.execution_eq (x : Emission ms outputs) :
    Versions.emitted ms outputs = Versions.source ms := by
  unfold Versions.emitted Versions.source
  rw [funext (fun i => funext (x.invoke_eq i)), funext x.predicate_eq]

theorem Emission.equivalent_iff (x : Emission ms outputs) (z : Emission ns targets) :
    Versions.EmittedEquivalent ms outputs entry ns targets other ↔
      Versions.Equivalent ms entry ns other := by
  rw [Versions.EmittedEquivalent, Versions.Equivalent, x.typed_iff, z.typed_iff,
    x.execution_eq, z.execution_eq]

theorem Emission.refines_iff (x : Emission ms outputs) (z : Emission ns targets) :
    Versions.EmittedRefines ms outputs entry ns targets other ↔
      Versions.Refines ms entry ns other := by
  rw [Versions.EmittedRefines, Versions.Refines, x.typed_iff, z.typed_iff,
    x.execution_eq, z.execution_eq]

theorem Emission.public_equivalent_iff (x : Emission ms outputs) (z : Emission ns targets) :
    Versions.EmittedPublicEquivalent ms outputs entry ns targets other ↔
      Versions.PublicEquivalent ms entry ns other := by
  rw [Versions.EmittedPublicEquivalent, Versions.PublicEquivalent, x.equivalent_iff z,
    x.exports_iff z, z.exports_iff x]

theorem Emission.public_refines_iff (x : Emission ms outputs) (z : Emission ns targets) :
    Versions.EmittedPublicRefines ms outputs entry ns targets other ↔
      Versions.PublicRefines ms entry ns other := by
  rw [Versions.EmittedPublicRefines, Versions.PublicRefines, x.refines_iff z, x.exports_iff z]

namespace Versions
variable {output : Kind} {c : Client} {goal : Property} {events : History} {y : Datum}

theorem PublicEquivalent.run_emitted_eq (h : PublicEquivalent ms entry ns other)
    (x : Checked ms entry text ds) (z : Checked ns other next es)
    (a : Emission ms outputs) (b : Emission ns targets)
    (typed : Typed ⟨text, ds⟩ output c) :
    runEmitted ms outputs entry c = runEmitted ns targets other c := by
  rw [a.run_eq, b.run_eq, h.run_eq x z typed]

theorem PublicEquivalent.emitted_property (h : PublicEquivalent ms entry ns other)
    (x : Checked ms entry text ds) (z : Checked ns other next es)
    (a : Emission ms outputs) (b : Emission ns targets)
    (proof : Ensures ⟨text, ds⟩ output c fun vs v => Public ms entry vs ∧ goal vs v) :
    ∃ vs v, runEmitted ms outputs entry c = some (vs, v) ∧
      runEmitted ns targets other c = some (vs, v) ∧
      Inputs [output] [v] ∧ Trace ⟨text, ds⟩ c vs v ∧ goal vs v := by
  simp only [a.run_eq, b.run_eq]
  exact h.property x z proof

theorem PublicRefines.emitted_property (h : PublicRefines ms entry ns other)
    (x : Checked ms entry text ds) (z : Checked ns other next es)
    (a : Emission ms outputs) (b : Emission ns targets)
    (proof : Ensures ⟨text, ds⟩ output c fun vs v => Public ms entry vs ∧ goal vs v) :
    ∃ vs v, runEmitted ns targets other c = some (vs, v) ∧ Inputs [output] [v] ∧
      Trace ⟨text, ds⟩ c vs v ∧ goal vs v := by
  have emitted := (a.public_refines_iff b).mpr h
  exact b.public_property z emitted.1.2.1 (h.reuse x z proof)

theorem PublicRefines.preserve_emitted (h : PublicRefines ms entry ns other)
    (x : Checked ms entry text ds) (z : Checked ns other next es)
    (a : Emission ms outputs) (b : Emission ns targets)
    (unique : UniquelySpecified text) (typed : Typed ⟨text, ds⟩ output c)
    (ran : runEmitted ms outputs entry c = some (events, y)) :
    runEmitted ns targets other c = some (events, y) := by
  rw [a.run_eq] at ran
  rw [b.run_eq]
  exact h.preserve x z unique typed ran

theorem PublicRefines.emitted_exact (h : PublicRefines ms entry ns other)
    (x : Checked ms entry text ds) (z : Checked ns other next es)
    (a : Emission ms outputs) (b : Emission ns targets)
    (unique : UniquelySpecified text)
    (proof : Ensures ⟨text, ds⟩ output c fun vs v => Public ms entry vs ∧ goal vs v) :
    ∃ vs v, runEmitted ms outputs entry c = some (vs, v) ∧
      runEmitted ns targets other c = some (vs, v) ∧
      Inputs [output] [v] ∧ Trace ⟨text, ds⟩ c vs v ∧ goal vs v := by
  simp only [a.run_eq, b.run_eq]
  exact h.exact x z unique proof

end Versions

def PublicEmittedRequest (ms outputs : List Module) (entry : List Nat) (q : Request) (r : Kind) :=
  q.Ready (version ms) r ∧ exposedEmitted outputs entry q = true

variable {r : Kind}

theorem Emission.request_iff (a : Emission ms outputs) :
    PublicEmittedRequest ms outputs entry q r ↔ PublicRequest ms entry q r := by
  rw [PublicEmittedRequest, PublicRequest, a.exposed_eq]

theorem Emission.lost_call (a : Emission ms outputs) (b : Emission ns targets)
    (ok : EmittedTyped ms outputs entry) {i j : Nat}
    (old : Versions.Exported ms entry (.pair i j) n) (lost : n ∉ emittedEntryExports targets other) :
    ∃ xs r v, PublicEmittedRequest ms outputs entry (.call n xs) r ∧ Inputs [r] [v] ∧
      runEmitted ms outputs entry (observeCall n xs) = some ([(.call n xs, v)], v) ∧
      runEmitted ns targets other (observeCall n xs) = none := by
  simp only [a.request_iff, a.run_eq, b.run_eq]
  exact (a.typed_iff.mp ok).lost_call old (mt b.entry_name_iff.mpr lost)

namespace Versions

theorem EmittedPublicEquivalent.request (h : EmittedPublicEquivalent ms outputs entry ns targets other)
    (old : PublicEmittedRequest ms outputs entry q r) :
    PublicEmittedRequest ns targets other q r ∧
      answerEmitted ms outputs q = answerEmitted ns targets q := by
  have a := h.1.1.1.1
  have b := h.1.2.1.1.1
  rw [b.request_iff, a.answer_eq, b.answer_eq]
  exact ((a.public_equivalent_iff b).mp h).request (a.request_iff.mp old)

theorem EmittedPublicRefines.request (h : EmittedPublicRefines ms outputs entry ns targets other)
    (old : PublicEmittedRequest ms outputs entry q r) :
    PublicEmittedRequest ns targets other q r ∧
      ∃ v, Inputs [r] [v] ∧ q.Specifies (version ms) v ∧
        runEmitted ns targets other (.ask q .done) = some ([(q, v)], v) := by
  have a := h.1.1.1.1
  have b := h.1.2.1.1.1
  have refines := (a.public_refines_iff b).mp h
  obtain ⟨ready, retains⟩ := refines.request (a.request_iff.mp old)
  obtain ⟨v, valid, post, ran⟩ := refines.1.2.1.public_request ready
  exact ⟨b.request_iff.mpr ready, v, valid, retains _ valid post, (b.run_eq other _).trans ran⟩

variable {params : List Kind} {xs : List Datum} {i j : Nat}

theorem EmittedPublicEquivalent.call (h : EmittedPublicEquivalent ms outputs entry ns targets other)
    (old : Exported ms entry (.pair i j) n)
    (sig : signatureOf ms i = some (params, r)) (valid : Inputs params xs) :
    ∃ k l v, Exported ns other (.pair k l) n ∧ n ∈ emittedEntryExports targets other ∧
      signatureOf ns k = some (params, r) ∧ Inputs [r] [v] ∧
      ReturnsEmitted ms outputs i j xs v ∧ ReturnsEmitted ns targets k l xs v := by
  have a := h.1.1.1.1
  have b := h.1.2.1.1.1
  obtain ⟨k, l, v, new, read, typed, one, two⟩ :=
    ((a.public_equivalent_iff b).mp h).call old sig valid
  exact ⟨k, l, v, new, b.entry_name_iff.mpr new.2, read, typed,
    a.returns_iff.mpr one, b.returns_iff.mpr two⟩

theorem EmittedPublicRefines.call (h : EmittedPublicRefines ms outputs entry ns targets other)
    (old : Exported ms entry (.pair i j) n)
    (sig : signatureOf ms i = some (params, r)) (valid : Inputs params xs) :
    ∃ k l v, Exported ns other (.pair k l) n ∧ n ∈ emittedEntryExports targets other ∧
      signatureOf ns k = some (params, r) ∧ Inputs [r] [v] ∧ ReturnsEmitted ns targets k l xs v ∧
      invokeEmitted ms outputs j (xs ++ [v]) = some (.ok (.bool true)) := by
  have a := h.1.1.1.1
  have b := h.1.2.1.1.1
  obtain ⟨k, l, v, new, read, typed, ret, post⟩ :=
    ((a.public_refines_iff b).mp h).call old sig valid
  exact ⟨k, l, v, new, b.entry_name_iff.mpr new.2, read, typed, b.returns_iff.mpr ret,
    (a.invoke_eq _ _).trans post⟩

end Versions

end Source.Project
