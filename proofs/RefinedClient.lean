import RefinementProof
import ClientLogic

/- A proof made using the old interface is reusable, including proofs of
   properties about order, intermediate responses and branch selection.
   Even an old client whose code is safe only under its callees' contracts
   is covered by the Ensures rule. -/
namespace Source
open Comparison Coverage Scalar Primitive
variable {a b : Version} {q : Request} {r output : Kind} {c : Client}
    {history : Client.History} {y : Datum} {goal : Client.Property}

theorem Request.Ready.retain (va : Verified a) (vb : Verified b) (ext : Extends a b)
    (h : q.Ready a r) :
    q.Ready b r ∧ ∀ x, Inputs [r] [x] → q.Specifies b x → q.Specifies a x := by
  cases h with
  | @call n i j ps k args named sig valid =>
    obtain ⟨t, target, law⟩ := ext _ _ named
    cases t with
    | guard => contradiction
    | pair m l =>
      obtain ⟨_, _, one, two, stronger⟩ := law
      rw [sig] at one
      cases one
      refine ⟨.call target two valid, ?_⟩
      intro x typed accepted
      simp only [Specifies, resolved vb target, Option.some.injEq, Task.pair.injEq] at accepted
      obtain ⟨_, _, ⟨rfl, rfl⟩, new⟩ := accepted
      exact ⟨i, j, resolved va named, stronger _ valid x typed new⟩
  | @guard n i p v named read valid domain =>
    obtain ⟨t, target, law⟩ := ext _ _ named
    cases t with
    | pair => contradiction
    | guard m =>
      obtain ⟨_, p', one, two, allowed, same⟩ := law
      rw [read] at one
      cases one
      have newDomain := (allowed _).mp domain
      refine ⟨.guard target two valid newDomain, ?_⟩
      intro x _ accepted
      simp only [Specifies, resolved vb target, Option.some.injEq, Task.guard.injEq] at accepted
      obtain ⟨_, _, answer, rfl, parsed, rfl, ok⟩ := accepted
      rw [two] at parsed
      cases parsed
      obtain ⟨_, first, _, oldLaws⟩ := va.1.1
      obtain ⟨_, second, _, newLaws⟩ := vb.1.1
      rw [va.2] at first
      rw [vb.2] at second
      cases first
      cases second
      refine ⟨i, p, answer, resolved va named, read, rfl, ?_⟩
      rw [← (guard_correct read).mpr (oldLaws _ named.1) _ domain, same _ domain]
      exact ok.trans ((guard_correct two).mpr (newLaws _ target.1) _ newDomain).symm

theorem Refines.client (h : Refines b.text a.text)
    (left : declarationsOf a.text = some a.ds) (right : declarationsOf b.text = some b.ds)
    (typed : Client.Typed a output c) :
    Client.Typed b output c ∧
      ∀ vs x, Client.Trace b c vs x → Client.Trace a c vs x := by
  obtain ⟨va, vb, ext⟩ := h.extension left right
  induction typed with
  | done valid => exact ⟨.done valid, fun _ _ steps => steps⟩
  | @ask q k f ready _ ih =>
    obtain ⟨next, retain⟩ := ready.retain va vb ext
    refine ⟨.ask next (fun x hx => (ih x hx).1), ?_⟩
    intro vs x steps
    obtain ⟨_, y, tail, rfl, other, valid, accepted, rest⟩ := steps
    cases next.result_kind vb other
    exact ⟨k, y, tail, rfl, ready, valid, retain y valid accepted, (ih y valid).2 _ _ rest⟩

theorem Refines.ensures (h : Refines b.text a.text)
    (left : declarationsOf a.text = some a.ds) (right : declarationsOf b.text = some b.ds)
    (proof : Client.Ensures a output c goal) : Client.Ensures b output c goal := by
  obtain ⟨va, vb, ext⟩ := h.extension left right
  induction c generalizing goal with
  | done => exact proof
  | ask q f ih =>
    obtain ⟨k, ready, rest⟩ := proof
    obtain ⟨next, retain⟩ := ready.retain va vb ext
    exact ⟨k, next, fun x valid ok => ih x (rest x valid (retain x valid ok))⟩

theorem Refines.sound (h : Refines b.text a.text)
    (left : declarationsOf a.text = some a.ds) (right : declarationsOf b.text = some b.ds)
    (proof : Client.Ensures a output c goal) :
    ∃ vs x, Client.run b c = some (vs, x) ∧ Inputs [output] [x] ∧ goal vs x :=
  (h.ensures left right proof).sound (h.extension left right).2.1

theorem Refines.exact_client (h : Refines b.text a.text)
    (left : declarationsOf a.text = some a.ds) (right : declarationsOf b.text = some b.ds)
    (old : UniquelySpecified a.text) (typed : Client.Typed a output c) :
    Client.run a c = Client.run b c ∧
      (Client.Trace a c history y ↔ Client.Trace b c history y) := by
  obtain ⟨va, vb, ext⟩ := h.extension left right
  obtain ⟨next, eq⟩ := typed.transfer va vb (ext.includes va vb old)
  refine ⟨eq, ?_, (h.client left right typed).2 _ _⟩
  intro trace
  obtain ⟨vs, z, run, _, actual⟩ := next.total vb
  have same := Option.some.inj ((trace.executed old left).symm.trans (eq.trans run))
  cases same
  exact actual

end Source

namespace Source.Comparison
open Scalar

-- A weaker specification breaks at least one caller proof. The replacement
-- may still compute the very same value in practice. The added trace is
-- necessarily executable if the replacement is itself specified uniquely.
def observeCall (n : List Nat) (args : List Datum) : Client :=
  .ask (.call n args) .done

variable {a b : Version} {n : List Nat} {i j k l : Nat}
    {args : List Datum} {x : Datum} {why : Rejection}

theorem ContractGap.client (va : Verified a) (vb : Verified b)
    (left : Named a (.pair i j) n) (right : Named b (.pair k l) n)
    (gap : ContractGap a b i j k l args x why) :
    ∃ r, Client.Typed a r (observeCall n args) ∧ Client.Typed b r (observeCall n args) ∧
      Client.Ensures a r (observeCall n args) (fun _ y => y ≠ x) ∧
      ¬ Client.Ensures b r (observeCall n args) (fun _ y => y ≠ x) ∧
      Client.Trace b (observeCall n args) [(.call n args, x)] x ∧
      ¬ Client.Trace a (observeCall n args) [(.call n args, x)] x := by
  have rejected := gap.rejected
  obtain ⟨ps, r, old, new, valid, typed, accepted, _⟩ := gap
  have ready : Request.Ready a (.call n args) r := .call left old valid
  have next : Request.Ready b (.call n args) r := .call right new valid
  have proof : Client.Ensures a r (observeCall n args) (fun _ y => y ≠ x) := by
    refine ⟨r, ready, fun y hy claim => ⟨hy, ?_⟩⟩
    rintro rfl
    simp only [Request.Specifies, Request.resolved va left, Option.some.injEq,
      Coverage.Task.pair.injEq] at claim
    obtain ⟨_, _, ⟨rfl, rfl⟩, ok⟩ := claim
    exact rejected ok
  have trace : Client.Trace b (observeCall n args) [(.call n args, x)] x :=
    ⟨r, x, [], rfl, next, typed, ⟨k, l, Request.resolved vb right, accepted⟩, rfl, rfl⟩
  exact ⟨r, .ask ready (fun _ h => .done h), .ask next (fun _ h => .done h),
    proof, fun h => (h.all_traces vb trace).2 rfl, trace,
    fun h => (proof.all_traces va h).2 rfl⟩

theorem ContractGap.different (va : Verified a) (vb : Verified b)
    (left : Named a (.pair i j) n) (right : Named b (.pair k l) n)
    (gap : ContractGap a b i j k l args x why) (unique : UniquelySpecified b.text) :
    ¬ Equivalent a.text b.text := by
  obtain ⟨_, typed, _, proof, _, trace, _⟩ := gap.client va vb left right
  intro h
  have same := (h.client va.2 vb.2 typed).2
  obtain ⟨_, _, run, _, ne⟩ := proof.sound va
  have eq := Option.some.inj (run.symm.trans (same.trans (trace.executed unique vb.2)))
  cases eq
  exact ne rfl

end Source.Comparison
