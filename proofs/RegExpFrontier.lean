import RegExpProduct

namespace ECMA.RegExp
open JSText

/- A breadth-first layer contains one representative prefix for each new
   product state. Discarding a repeated state cannot discard a shortest
   witness because the remaining suffix works from its earlier visit. -/
structure Node where
  state : Pair
  word : Units
  deriving Repr

def Node.child (n : Node) (u : UInt16) : Node :=
  ⟨n.state.step u, n.word ++ [u]⟩

def children (front : List Node) : List Node :=
  front.flatMap fun n => n.state.alphabet.map n.child

def fresh (seen : List Pair) : List Node → List Node
  | [] => []
  | n :: ns =>
      if n.state ∈ seen then fresh seen ns else n :: fresh (n.state :: seen) ns

def visited (seen : List Pair) (front : List Node) : List Pair :=
  front.map Node.state ++ seen

def nextLayer (seen : List Pair) (front : List Node) : List Node :=
  fresh (visited seen front) (children front)

def mismatch (front : List Node) : Option Node :=
  front.find? fun n => n.state.bad

theorem fresh_sub (seen : List Pair) (ns : List Node) : fresh seen ns ⊆ ns := by
  induction ns generalizing seen with
  | nil => simp [fresh]
  | cons n ns ih =>
      rw [fresh]
      split
      · exact fun _ h => List.mem_cons_of_mem n (ih seen h)
      · intro m h
        rcases List.mem_cons.mp h with rfl | h
        · exact .head _
        · exact List.mem_cons_of_mem n (ih _ h)

theorem retained (seen : List Pair) (ns : List Node) (n : Node)
    (mem : n ∈ ns) (unseen : n.state ∉ seen) :
    ∃ m ∈ fresh seen ns, n.state = m.state := by
  induction ns generalizing seen with
  | nil => contradiction
  | cons m ms ih =>
      rw [fresh]
      split
      · rename_i known
        rcases List.mem_cons.mp mem with rfl | h
        · contradiction
        · exact ih seen h unseen
      · by_cases eq : n.state = m.state
        · exact ⟨m, .head _, eq⟩
        · rcases List.mem_cons.mp mem with rfl | h
          · contradiction
          · obtain ⟨k, inTail, same⟩ := ih (m.state :: seen) h (by simp [eq, unseen])
            exact ⟨k, List.mem_cons_of_mem m inTail, same⟩

structure Layer (origin : Pair) (depth : Nat) (seen : List Pair) (front : List Node) : Prop where
  reached : ∀ n ∈ front, n.word.length = depth ∧ origin.walk n.word = n.state
  known : ∀ s ∈ seen, ∃ xs : Units, xs.length < depth ∧ origin.walk xs = s
  covers : ∀ xs, origin.Shortest xs →
    ∃ n ∈ front, ∃ ys : Units, n.state.Fails ys ∧ depth + ys.length ≤ xs.length

variable {origin : Pair} {depth : Nat} {seen : List Pair} {front : List Node}

theorem initial_layer (origin : Pair) : Layer origin 0 [] [⟨origin, []⟩] where
  reached := by
    intro n mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl, rfl⟩
  known := by simp
  covers := fun xs failed => ⟨⟨origin, []⟩, .head _, xs, failed.1, by simp⟩

theorem Layer.lower (layer : Layer origin depth seen front)
    (xs : Units) (h : origin.Fails xs) : depth ≤ xs.length := by
  obtain ⟨ys, minimal⟩ := origin.shortest_exists xs h
  obtain ⟨_, _, _, _, shorter⟩ := layer.covers ys minimal
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) shorter) (minimal.2 xs h)

theorem Layer.found (layer : Layer origin depth seen front) (n : Node)
    (hit : mismatch front = some n) : n.word.length = depth ∧ origin.Shortest n.word := by
  obtain ⟨len, reach⟩ := layer.reached n (List.mem_of_find?_eq_some hit)
  refine ⟨len, ?_, fun xs h => len ▸ layer.lower xs h⟩
  rw [Pair.Fails, reach]
  exact List.find?_some (p := fun n : Node => n.state.bad) hit

theorem Layer.visited_reached (layer : Layer origin depth seen front) (s : Pair)
    (mem : s ∈ visited seen front) : ∃ xs : Units, xs.length < depth + 1 ∧ origin.walk xs = s := by
  rcases List.mem_append.mp mem with h | h
  · obtain ⟨n, m, rfl⟩ := List.mem_map.mp h
    obtain ⟨len, reach⟩ := layer.reached n m
    exact ⟨n.word, by omega, reach⟩
  · obtain ⟨xs, len, reach⟩ := layer.known s h
    exact ⟨xs, by omega, reach⟩


theorem Layer.next (layer : Layer origin depth seen front) (good : mismatch front = none) :
    Layer origin (depth + 1) (visited seen front) (nextLayer seen front) where
  known := layer.visited_reached
  reached := by
    intro m mem
    obtain ⟨n, h, child⟩ := List.mem_flatMap.mp (fresh_sub _ (children front) mem)
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp child
    obtain ⟨len, reach⟩ := layer.reached n h
    rw [Node.child]
    simp only [List.length_append, List.length_cons, List.length_nil, len, Pair.walk_append, reach]
    exact ⟨trivial, rfl⟩
  covers := by
    intro xs minimal
    obtain ⟨n, h, ys, failure, short⟩ := layer.covers xs minimal
    cases ys with
    | nil =>
        exact False.elim (List.find?_eq_none.mp good n h failure)
    | cons u tail =>
        obtain ⟨v, hv, same⟩ := n.state.covers u
        have child : n.child v ∈ children front :=
          List.mem_flatMap.mpr ⟨n, h, List.mem_map.mpr ⟨v,hv,rfl⟩⟩
        have failed : (n.child v).state.Fails tail := by
          change (n.state.step v).Fails tail
          rw [← same]
          exact failure
        rw [List.length_cons] at short
        have unseen : (n.child v).state ∉ visited seen front := by
          intro seenChild
          obtain ⟨zs, len, reach⟩ := layer.visited_reached _ seenChild
          have earlier : origin.Fails (zs ++ tail) := by
            rw [Pair.Fails, Pair.walk_append, reach]
            exact failed
          have impossible := minimal.2 (zs ++ tail) earlier
          rw [List.length_append] at impossible
          omega
        obtain ⟨m, hm, eq⟩ := retained _ _ _ child unseen
        exact ⟨m, hm, tail, eq ▸ failed, by omega⟩

end ECMA.RegExp
