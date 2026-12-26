import SourceSites
import Calls

namespace Source
def declaredCalls (text : List Nat) (ds : List Coverage.Decl) : Option (List (Nat × Nat)) := do
  let source ← entries text
  guard (source.length == ds.length)
  let rows ← (ds.zip source).mapM fun (d, e) => do
    guard (e.head = header d)
    let calls ← sites text.length e.body
    some (calls.filterMap fun site =>
      (ds.find? (fun target => target.name == site.name)).map (fun target => (d.id, target.id)))
  some rows.flatten

def graphEdges (g : Calls.Graph) : List (Nat × Nat) :=
  g.edges ++ g.countdowns.map (fun i => (i, i))

-- Repeated calls may map to one edge. Check inclusion in both directions.
def callsMatch (text : List Nat) (ds : List Coverage.Decl) (g : Calls.Graph) : Bool :=
  recursionsChecked text ds g.countdowns &&
  match declaredCalls text ds with
  | none => false
  | some seen => seen.all (graphEdges g).contains && (graphEdges g).all seen.contains

theorem calls_iff {text : List Nat} {ds : List Coverage.Decl} {g : Calls.Graph}
    (checked : callsMatch text ds g = true) (i j : Nat) :
    (i, j) ∈ (declaredCalls text ds).getD [] ↔
      (i, j) ∈ g.edges ∨ i = j ∧ i ∈ g.countdowns := by
  cases h : declaredCalls text ds with
  | none => simp [callsMatch, h] at checked
  | some seen =>
    simp only [callsMatch, h, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at checked
    have both : (i, j) ∈ seen ↔ (i, j) ∈ graphEdges g :=
      ⟨checked.2.1 _, checked.2.2 _⟩
    simp only [Option.getD_some, both, graphEdges, List.mem_append, List.mem_map, Prod.mk.injEq]
    grind

open Calls

-- Use the bound and subtraction extracted from the declaration itself.
inductive SourceCall (text : List Nat) (ds : List Coverage.Decl) : Frame → Frame → Prop where
  | direct (outer inner : Frame)
      (member : (outer.id, inner.id) ∈ (declaredCalls text ds).getD [])
      (distinct : outer.id ≠ inner.id) : SourceCall text ds inner outer
  | previous (i : Nat) (n : Int) (r : Recurrence) (k : Nat)
      (member : (i, i) ∈ (declaredCalls text ds).getD [])
      (parsed : recurrence text ds i = some r)
      (branch : (r.bound : Int) < n) (offset : k ∈ r.offsets) :
      SourceCall text ds ⟨i, n-k⟩ ⟨i, n⟩

theorem nested_iff {text : List Nat} {ds : List Coverage.Decl} {g : Graph}
    (valid : Valid ds g) (checked : callsMatch text ds g = true) (inner outer : Frame) :
    SourceCall text ds inner outer ↔ Nested g inner outer := by
  have distinct (i j : Nat) (e : (i, j) ∈ g.edges) : i ≠ j := by
    rintro rfl
    exact Nat.lt_irrefl _ (valid.2.2.2.1 _ e).2.2
  have recs : recursionsChecked text ds g.countdowns = true :=
    (Bool.and_eq_true _ _ |>.mp checked).1
  constructor
  · intro h
    cases h with
    | direct caller callee member ne =>
      have edge := (calls_iff checked _ _).mp member
      exact .call _ _ (edge.resolve_right fun h => ne h.1)
    | previous i n r k member parsed branch offset =>
      have self := (calls_iff checked _ _).mp member
      have hi := (self.resolve_left (fun h => distinct i i h rfl)).2
      obtain ⟨r', hr, _, _, every⟩ := recursion_checked recs hi
      have same := Option.some.inj (hr.symm.trans parsed)
      subst r'
      rw [every k offset]
      exact .previous i n hi (by omega)
  · intro h
    cases h with
    | call caller callee edge =>
      exact .direct _ _ ((calls_iff checked _ _).mpr (.inl edge)) (distinct _ _ edge)
    | previous i n member pos =>
      obtain ⟨r, hr, bound, nonempty, every⟩ := recursion_checked recs member
      obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil r.offsets nonempty
      have one := every k hk
      subst k
      exact .previous i n r 1 ((calls_iff checked i i).mpr (.inr ⟨rfl, member⟩))
        hr (by omega) hk

theorem calls_terminate {text : List Nat} {ds : List Coverage.Decl} {g : Graph}
    (valid : Valid ds g) (checked : callsMatch text ds g = true) (chain : Nat → Frame) :
    ¬ ∀ i, SourceCall text ds (chain (i+1)) (chain i) :=
  fun h => no_infinite_calls valid chain fun i => (nested_iff valid checked _ _).mp (h i)

theorem source_callee {text : List Nat} {ds : List Coverage.Decl} {g : Graph}
    {cs : List Coverage.Claim} (valid : Valid ds g) (checked : callsMatch text ds g = true)
    (verified : Coverage.Correct ds cs) {inner outer : Frame} (h : SourceCall text ds inner outer) :
    ∃ c ∈ cs, inner.id ∈ Coverage.slots c.task ∧ c.law :=
  verified_callee valid verified ((nested_iff valid checked _ _).mp h)

end Source
