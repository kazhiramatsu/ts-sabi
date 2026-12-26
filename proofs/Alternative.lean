import Specification

/- A loose specification has an explicit witness. In a verified program
   one of the permitted answers can always be chosen to be the actual
   result, leaving the other as an accepted but unreachable answer. -/
namespace Source.Scalar
variable {text : List Nat} {ds : List Coverage.Decl} {i j : Nat}

def Alternative (text : List Nat) (ds : List Coverage.Decl) (i j : Nat) :=
  ∃ args x y, Ambiguous text ds i j args x y

theorem Alternative.refutes (bad : Alternative text ds i j) :
    ¬ SingleValued text ds i j := by
  obtain ⟨_, _, _, h⟩ := bad
  exact h.refutes

theorem Alternative.iff (typed : TypedTotal text ds i j) :
    Alternative text ds i j ↔ ¬ SingleValued text ds i j := by
  refine ⟨Alternative.refutes, fun bad => Classical.byContradiction fun h => bad ?_⟩
  intro ps k sig args valid x y hx hy one two
  obtain ⟨_, _, body, post, _⟩ := typed
  rw [sig] at body
  cases body
  exact Classical.byContradiction fun ne =>
    h ⟨args, x, y, ps, k, sig, post, valid, hx, hy, one, two, ne⟩

theorem Alternative.unreachable (bad : Alternative text ds i j)
    (typed : TypedTotal text ds i j) :
    ∃ args v w, Returns text ds i j args v ∧ Ambiguous text ds i j args v w ∧
      invoke text ds i args ≠ some (.ok w) := by
  obtain ⟨args, x, y, ps, k, sig, post, valid, hx, hy, one, two, ne⟩ := bad
  obtain ⟨_, _, body, _, _, law⟩ := typed
  rw [sig] at body
  cases body
  obtain ⟨v, ok, domain, _, unique⟩ := law args valid
  by_cases eq : v = x
  · subst x
    exact ⟨args, v, y, ok, ⟨_, _, sig, post, valid, domain, hy, ok.2, two, ne⟩,
      fun h => ne (unique _ h)⟩
  · exact ⟨args, v, x, ok, ⟨_, _, sig, post, valid, domain, hx, ok.2, one, eq⟩,
      fun h => eq (unique _ h)⟩

end Source.Scalar
