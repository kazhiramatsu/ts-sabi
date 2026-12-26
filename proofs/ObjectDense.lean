import ObjectIndex

/- Dense arrays used as ordinary array-like inputs or as return values.
   Indices are actual UTF-16 keys and the array length is nonenumerable
   and nonconfigurable. Array length mutation is outside this layout. -/
namespace ECMA.Objects.Dense

def lengthKey : Key := .str [108,101,110,103,116,104]

def data (value : Val) : Descriptor := {kind := .data value true}

def arrayObject (proto : Option Ref) (items : List Val) : Obj :=
  { proto
    props := (items.zipIdx.map fun (value,i) => (Key.index i,data value)) ++
      [(lengthKey, {
        kind := .data (.prim (.num (.fromBig items.length))) true
        enumerable := false
        configurable := false})] }

private theorem entries_lookup {items : List Val} {i : Nat} {v : Val} (first : Nat)
    (atIndex : items[i]? = some v) :
    (((items.zipIdx first).map (fun (x,j) => (Key.index j,data x))).lookup (Key.index (first+i))) =
      some (data v) := by
  induction items generalizing first i with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.map_cons]
    cases i with
    | zero =>
      simp at atIndex
      subst x
      exact List.lookup_cons_self
    | succ i =>
      have different : Key.index (first + (i+1)) ≠ Key.index first :=
        fun eq => (show first + (i+1) ≠ first by omega) (Key.index_injective eq)
      rw [List.lookup_cons,beq_eq_false_iff_ne.mpr different]
      rw [show first + (i+1) = first + 1 + i by omega]
      exact ih (first+1) atIndex

theorem array_index {items : List Val} {i : Nat} {v : Val} (proto : Option Ref)
    (atIndex : items[i]? = some v) :
    (arrayObject proto items).own (.index i) = some (data v) := by
  have entry := entries_lookup 0 atIndex
  rw [Nat.zero_add] at entry
  simp only [Obj.own,arrayObject,List.lookup_append,entry,Option.some_or]

theorem index_ne_length (i : Nat) : Key.index i ≠ lengthKey := by
  intro same
  have bound := (Key.index_units same 108 (by simp)).2
  contradiction

theorem array_length (proto : Option Ref) (items : List Val) :
    (arrayObject proto items).own lengthKey = some {
      kind := .data (.prim (.num (.fromBig items.length))) true,
      enumerable := false,configurable := false } := by
  have absent : (items.zipIdx.map fun (v,i) => (Key.index i,data v)).lookup lengthKey = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p hit
    obtain ⟨⟨v,i⟩,_,rfl⟩ := List.mem_map.mp hit
    exact bne_iff_ne.mpr (Ne.symm (index_ne_length i))
  rw [Obj.own,arrayObject,List.lookup_append,absent]
  rfl

section
variable {h : Heap} {p : Ref} {proto : Option Ref} {items : List Val}
    {i : Nat} {v : Val}

theorem get_data (hooks : Hooks) {k : Key} {w e c : Bool}
    (own : (h p).own k = some ⟨.data v w,e,c⟩) (fuel : Nat) :
    ordinaryGet hooks (fuel+1) p k (.ref p) h = some ⟨h,.ok v,[]⟩ := by
  rw [ordinaryGet]
  simp [Bind.bind,bindAction,current,own,ret]

theorem get_index (hooks : Hooks) (shape : h p = arrayObject proto items)
    (atIndex : items[i]? = some v) (fuel : Nat) :
    ordinaryGet hooks (fuel+1) p (.index i) (.ref p) h = some ⟨h,.ok v,[]⟩ := by
  exact get_data hooks (w := true) (e := true) (c := true)
    (by rw [shape]; exact array_index _ atIndex) fuel

theorem get_length (hooks : Hooks) (shape : h p = arrayObject proto items) (fuel : Nat) :
    ordinaryGet hooks (fuel+1) p lengthKey (.ref p) h =
      some ⟨h,.ok (.prim (.num (.fromBig items.length))),[]⟩ := by
  exact get_data hooks (w := true) (e := false) (c := false)
    (by rw [shape]; exact array_length _ _) fuel

end
end ECMA.Objects.Dense
