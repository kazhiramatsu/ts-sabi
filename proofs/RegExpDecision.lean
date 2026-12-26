import RegExpFrontier

namespace ECMA.RegExp
open JSText

/- Breadth-first product search, terminating on a disagreement or an
   exhausted frontier. The only depth limit is the ECMAScript string bound.
   No user-supplied fuel is interpreted as success. -/
def explore : Nat → List Pair → List Node → Option Units
  | 0, _, _ => none
  | fuel + 1, seen, front =>
      if front.isEmpty then none else
      match mismatch front with
      | some n => some n.word
      | none => explore fuel (visited seen front) (nextLayer seen front)

def Pair.findExact (s : Pair) : Option Units := explore limit [] [⟨s, []⟩]

def SearchResult (s : Pair) (bound : Nat) : Option Units → Prop
  | some xs => xs.length < bound ∧ s.Shortest xs
  | none => ∀ xs, s.Fails xs → bound ≤ xs.length

theorem explore_result (origin : Pair) (fuel depth : Nat) (seen : List Pair) (front : List Node)
    (layer : Layer origin depth seen front) :
    SearchResult origin (depth + fuel) (explore fuel seen front) := by
  induction fuel generalizing depth seen front with
  | zero => exact layer.lower
  | succ fuel ih =>
      rw [explore]
      split
      · rename_i empty
        have nil := List.isEmpty_iff.mp empty
        intro xs h
        obtain ⟨ys, minimal⟩ := origin.shortest_exists xs h
        obtain ⟨n, mem, _⟩ := layer.covers ys minimal
        rw [nil] at mem
        contradiction
      · split
        · rename_i n hit
          obtain ⟨len, minimal⟩ := layer.found n hit
          exact ⟨by omega, minimal⟩
        · rename_i good
          rw [show depth + (fuel + 1) = (depth + 1) + fuel by omega]
          exact ih _ _ _ (layer.next good)

theorem Pair.exact_result (s : Pair) : SearchResult s limit s.findExact :=
  explore_result s limit 0 [] [⟨s, []⟩] (initial_layer s)

theorem Pair.none_iff (s : Pair) : s.findExact = none ↔ ∀ xs : Units, Valid xs → ¬s.Fails xs := by
  have proof := s.exact_result
  cases h : s.findExact with
  | none =>
      rw [h] at proof
      exact ⟨fun _ xs legal bad => Nat.not_lt.mpr (proof xs bad) legal, fun _ => rfl⟩
  | some xs =>
      rw [h] at proof
      exact ⟨fun h => by contradiction, fun ok => False.elim (ok xs proof.1 proof.2.1)⟩

theorem Pair.some_iff (s : Pair) :
    s.findExact.isSome = true ↔ ∃ xs : Units, Valid xs ∧ s.Fails xs := by
  constructor
  · intro p
    obtain ⟨xs, found⟩ := Option.isSome_iff_exists.mp p
    have proof := s.exact_result
    rw [found] at proof
    exact ⟨xs, proof.1, proof.2.1⟩
  · rintro ⟨xs, legal, h⟩
    cases found : s.findExact with
    | none => exact False.elim (s.none_iff.mp found xs legal h)
    | some => rfl

end ECMA.RegExp
