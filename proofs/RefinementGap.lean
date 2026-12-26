import RefinedClient

/- The counterexample need not be materialized. An exact length can be
   enough to prove rejection or a fault and the loss of a client property. -/
namespace Source.Comparison
open Scalar

def HasGap (a b : Version) (i j k l : Nat) (reason : Rejection) :=
  ∃ args x, ContractGap a b i j k l args x reason

variable {a b : Version} {n : List Nat} {i j k l : Nat} {why : Rejection}
    {ps : List Kind} {r : Kind}

theorem HasGap.refutes (bad : HasGap a b i j k l why) :
    ¬ Retains a b (.pair i j) (.pair k l) := by
  obtain ⟨_, _, gap⟩ := bad
  exact gap.refutes

theorem HasGap.client (va : Verified a) (vb : Verified b)
    (left : Named a (.pair i j) n) (right : Named b (.pair k l) n)
    (bad : HasGap a b i j k l why) :
    ∃ args x r, Client.Ensures a r (observeCall n args) (fun _ y => y ≠ x) ∧
      ¬ Client.Ensures b r (observeCall n args) (fun _ y => y ≠ x) := by
  obtain ⟨args, x, gap⟩ := bad
  obtain ⟨r, _, _, proof, lost, _⟩ := gap.client va vb left right
  exact ⟨args, x, r, proof, lost⟩

-- When the old postcondition is total, a violation with matching
-- signatures always has a concrete candidate on which it returns false.
theorem HasGap.iff_of_total
    (one : signatureOf a.text a.ds i = some (ps, r))
    (two : signatureOf b.text b.ds k = some (ps, r))
    (post : signatureOf a.text a.ds j = some (ps ++ [r], .bool))
    (total : TotalPost a.text a.ds j) :
    HasGap a b i j k l .no ↔ ¬ Retains a b (.pair i j) (.pair k l) := by
  refine ⟨HasGap.refutes, fun bad => Classical.byContradiction fun noGap => ?_⟩
  obtain ⟨_, sig, law⟩ := total
  rw [post] at sig
  cases sig
  refine bad ⟨_, _, one, two, ?_⟩
  intro args valid x typed accepted
  obtain ⟨answer, run⟩ := law _ (valid.append typed)
  cases answer with
  | true => exact run
  | false => exact (noGap ⟨args, x, ps, r, one, two, valid, typed, accepted, run⟩).elim

end Source.Comparison
