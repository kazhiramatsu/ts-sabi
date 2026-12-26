import JavaScriptVersion
import JavaScriptClient

/- External clients of two emitted modules. A client may observe every
   intermediate answer and choose its next request accordingly. A new
   export can make a formerly unavailable request succeed, so one-way
   retention of exports protects successful old calls only. -/
namespace Source.JavaScript
open Comparison Scalar Client

variable {a b : Version} {left right : List Nat} {c : Client} {output : Kind}
    {goal : Property} {events : History} {y : Datum}

theorem PreservesExports.requests (kept : PreservesExports left right)
    (x : Agrees a.text left a.ds) (z : Agrees b.text right b.ds) :
    ∀ q, exposed (expectedBindings a.text) q → exposed (expectedBindings b.text) q := by
  intro q
  rw [← x.surface, ← z.surface]
  exact kept.visible (match q with | .call n _ | .guard n _ => n)

theorem PreservesExports.history (kept : PreservesExports left right)
    (x : Agrees a.text left a.ds) (z : Agrees b.text right b.ds)
    (visible : Public a.text events) : Public b.text events :=
  fun step member => kept.requests (a := a) (b := b) x z step.1 (visible step member)

-- Only continuations reached after an answer satisfying the old
-- specification need to have a proof. The specification may be weak.
private theorem same_execution (va : Verified a) (vb : Verified b) (incl : Includes a b)
    (proof : Ensures a output c goal) : Client.run a c = Client.run b c := by
  induction c generalizing goal with
  | done => rfl
  | ask q f ih =>
    obtain ⟨_, ready, rest⟩ := proof
    obtain ⟨_, same⟩ := ready.transfer va vb incl
    obtain ⟨answer, actual, valid, post⟩ := ready.total va
    simp only [Client.run, ← same, actual, Option.bind_eq_bind, Option.bind_some,
      ih answer (rest answer valid post)]

private theorem public_transfer (kept : PreservesExports left right)
    (x : Agrees a.text left a.ds) (z : Agrees b.text right b.ds)
    (same : Client.run a c = Client.run b c)
    (ran : runPublic a left c = some (events, y)) :
    runPublic b right c = some (events, y) := by
  obtain ⟨old, visible⟩ := x.public_iff.mp ran
  exact z.public_iff.mpr ⟨same.symm.trans old, kept.history (a := a) (b := b) x z visible⟩

namespace Versions

-- An unchanged export surface preserves both success and failed access.
theorem PublicEquivalent.run_eq (h : PublicEquivalent a b left right)
    (x : Agrees a.text left a.ds) (z : Agrees b.text right b.ds)
    (typed : Typed a output c) : runPublic a left c = runPublic b right c := by
  have eq := (Agrees.equivalent_iff (a := a) (b := b) x z).mp h.1
  have same := (eq.client (a := a) (b := b) x.read z.read typed).2
  apply Option.ext
  rintro ⟨vs, result⟩
  exact ⟨public_transfer h.2.1 x z same, public_transfer h.2.2 z x same.symm⟩

-- The old proof certifies safety along precisely the paths that can run.
-- Equivalence transfers a statement about those runs without requiring
-- the two versions to use equivalent postconditions.
theorem PublicEquivalent.property (h : PublicEquivalent a b left right)
    (x : Agrees a.text left a.ds) (z : Agrees b.text right b.ds)
    (proof : Ensures a output c fun vs v => Public a.text vs ∧ goal vs v) :
    ∃ vs v, runPublic a left c = some (vs, v) ∧ runPublic b right c = some (vs, v) ∧
      Inputs [output] [v] ∧ Trace a c vs v ∧ goal vs v := by
  have eq := (Agrees.equivalent_iff (a := a) (b := b) x z).mp h.1
  obtain ⟨va, vb, incl⟩ := eq.includes (a := a) (b := b) x.read z.read
  have same := same_execution va vb incl proof
  obtain ⟨vs, v, ran, valid, trace, visible, holds⟩ := proof.with_trace.sound va
  have old : runPublic a left c = some (vs, v) := x.public_iff.mpr ⟨ran, visible⟩
  exact ⟨vs, v, old, public_transfer h.2.1 x z same old, valid, trace, holds⟩

-- Refinement additionally transfers the contract-level proof itself.
-- New possible replies can be used wherever the old contract allowed them.
theorem PublicRefines.reuse (h : PublicRefines a b left right)
    (x : Agrees a.text left a.ds) (z : Agrees b.text right b.ds)
    (proof : Ensures a output c fun vs v => Public a.text vs ∧ goal vs v) :
    Ensures b output c fun vs v => Public b.text vs ∧ Trace a c vs v ∧ goal vs v := by
  have refines := (Agrees.refines_iff (a := a) (b := b) x z).mp h.1
  apply (refines.ensures (a := a) (b := b) x.read z.read proof.with_trace).weaken
  rintro vs v ⟨trace, visible, holds⟩
  exact ⟨h.2.history (a := a) (b := b) x z visible, trace, holds⟩

theorem PublicRefines.property (h : PublicRefines a b left right)
    (x : Agrees a.text left a.ds) (z : Agrees b.text right b.ds)
    (proof : Ensures a output c fun vs v => Public a.text vs ∧ goal vs v) :
    ∃ vs v, runPublic b right c = some (vs, v) ∧ Inputs [output] [v] ∧
      Trace a c vs v ∧ goal vs v := by
  have correct := z.typed_iff.mp h.1.2.1
  exact z.public_property correct (h.reuse x z proof)

-- With a unique old specification, actual successful executions agree,
-- even if there are extra exports or extra private helpers.
theorem PublicRefines.preserve (h : PublicRefines a b left right)
    (x : Agrees a.text left a.ds) (z : Agrees b.text right b.ds)
    (unique : UniquelySpecified a.text) (typed : Typed a output c)
    (ran : runPublic a left c = some (events, y)) :
    runPublic b right c = some (events, y) := by
  have refines := (Agrees.refines_iff (a := a) (b := b) x z).mp h.1
  obtain ⟨va, vb, ext⟩ := refines.extension (a := a) (b := b) x.read z.read
  exact public_transfer h.2 x z (typed.transfer va vb (ext.includes va vb unique)).2 ran

theorem PublicRefines.exact (h : PublicRefines a b left right)
    (x : Agrees a.text left a.ds) (z : Agrees b.text right b.ds)
    (unique : UniquelySpecified a.text)
    (proof : Ensures a output c fun vs v => Public a.text vs ∧ goal vs v) :
    ∃ vs v, runPublic a left c = some (vs, v) ∧ runPublic b right c = some (vs, v) ∧
      Inputs [output] [v] ∧ Trace a c vs v ∧ goal vs v := by
  obtain ⟨vs, v, ran, valid, trace, holds⟩ := h.property x z proof
  have visible := (proof.all_traces ⟨unique.1, x.read⟩ trace).2.1
  exact ⟨vs, v, x.public_iff.mpr ⟨trace.executed unique x.read, visible⟩,
    ran, valid, trace, holds⟩

end Versions
end Source.JavaScript
