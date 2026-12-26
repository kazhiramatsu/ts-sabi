import EcmaArrayRangeDense

/- Two distinct selections can always be separated by a constant-zero
   input with at most one nonzero element. The compact witness contains
   just that position and value, so the kernel never needs to construct
   the entire array at the uint32 limit. -/
namespace ECMA.Arrays.Sparse.RangeOps

structure Marker where
  index : Nat
  value : Int
  deriving DecidableEq

def Marker.input (m : Marker) (n : Nat) := (List.replicate n (0 : Int)).set m.index m.value

def Marker.read (m : Marker) : Pick → Int
  | .source i => if m.index = i then m.value else 0
  | .constant x => x

def separate : Pick → Pick → Marker
  | .source i, .source _ => ⟨i,1⟩
  | .source i, .constant x | .constant x, .source i => ⟨i,x+1⟩
  | .constant _, .constant _ => ⟨0,0⟩

variable {n i : Nat} {p q : Pick} {xs : List Int}

theorem Marker.length (m : Marker) (n : Nat) : (m.input n).length = n := by
  rw [input, List.length_set, List.length_replicate]

theorem Marker.lookup (m : Marker) (inside : p.inside n) :
    p.lookup (m.input n) = m.read p := by
  cases p with
  | constant => rfl
  | source j =>
    have h : j < n := inside
    by_cases eq : m.index = j
    · simp [Pick.lookup, input, eq, h, read]
    · simp [Pick.lookup, input, eq, h, read]

theorem marker_bound (inside : i < n) (a : p.inside n) (b : q.inside n) :
    (separate p q).index < n := by
  cases p <;> cases q <;> first | exact a | exact b | exact Nat.zero_lt_of_lt inside

theorem separated (bad : p ≠ q) : (separate p q).read p ≠ (separate p q).read q := by
  cases p <;> cases q <;> simp [separate, Marker.read] at * <;> grind

theorem distinguish (a : p.inside n) (b : q.inside n) (bad : p ≠ q) :
    p.lookup ((separate p q).input n) ≠ q.lookup ((separate p q).input n) := by
  rw [Marker.lookup _ a, Marker.lookup _ b]
  exact separated bad

theorem index_diff {c : Int} {steps spec : List Step}
    (inside : i < xs.length)
    (diff : (pickAt c xs.length steps i).lookup xs ≠ (pickAt c xs.length spec i).lookup xs) :
    applySteps xs c steps ≠ applySteps xs c spec := by
  intro same
  have left := index_steps c steps inside
  rw [same, index_steps c spec inside] at left
  exact diff (Option.some.inj left.symm)

theorem symbolic_iff (steps spec : List Step) :
    (∀ xs : List Int, xs.length < NativeArray.limit → ∀ c,
      applySteps xs c steps = applySteps xs c spec) ↔
    (∀ (c : Int) (n i : Nat), n < NativeArray.limit → i < n →
      pickAt c n steps i = pickAt c n spec i) := by
  constructor
  · intro all c n i valid inside
    apply Classical.byContradiction
    intro bad
    let m := separate (pickAt c n steps i) (pickAt c n spec i)
    have legal : (m.input n).length < NativeArray.limit := by rw [Marker.length]; exact valid
    have h : i < (m.input n).length := by rw [Marker.length]; exact inside
    apply index_diff h _ (all _ legal c)
    rw [Marker.length]
    exact distinguish (pick_inside steps c inside) (pick_inside spec c inside) bad
  · intro same xs valid c
    apply List.ext_getElem (by rw [length_steps, length_steps])
    intro i left right
    have h : i < xs.length := by rw [length_steps] at left; exact left
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem left, ← List.getElem?_eq_getElem right,
      index_steps c steps h, index_steps c spec h, same c _ i valid h]

end ECMA.Arrays.Sparse.RangeOps
