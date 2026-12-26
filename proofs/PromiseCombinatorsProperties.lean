import PromiseCombinatorsRead

/- Read observable own properties of the completed result by index.
   These laws cover duplicate input values and fresh snapshot identity.
   The keys are the object's actual UTF-16 decimal strings. -/
namespace ECMA.Promises.Combinators.Source
open Objects

theorem array_index {items : List Val} {i : Nat} {v : Val} (a : Arena)
    (atIndex : items[i]? = some v) :
    (arrayObject a items).own (.index i) = some (data v) :=
  Dense.array_index a.arrayProto atIndex

theorem index_ne_length (i : Nat) : Key.index i ≠ lengthKey := Dense.index_ne_length i

theorem array_length (a : Arena) (items : List Val) :
    (arrayObject a items).own lengthKey = some {
      kind := .data (.prim (.num (.fromBig items.length))) true,
      enumerable := false, configurable := false } :=
  Dense.array_length a.arrayProto items

private def installSnapshots (a : Arena) (h : Heap) (xs : List Obj) (base : Nat) :=
  (xs.zipIdx base).foldl (fun state (obj,i) => put state (a.snapshot i) obj) h

theorem snapshot_injective (a : Arena) : Function.Injective a.snapshot := by
  intro i j eq
  exact (show ∀ p : Nat, p+4+2*i = p+4+2*j → i = j by omega) a.target eq

private theorem snapshots_before (a : Arena) (h : Heap) (xs : List Obj)
    {i base : Nat} (lt : i < base) :
    installSnapshots a h xs base (a.snapshot i) = h (a.snapshot i) := by
  induction xs generalizing h base with
  | nil => rfl
  | cons x xs ih =>
    have ne : a.snapshot i ≠ a.snapshot base := fun eq => Nat.ne_of_lt lt (snapshot_injective a eq)
    simp only [installSnapshots, List.zipIdx_cons, List.foldl_cons]
    exact (ih _ (show i < base+1 by omega)).trans (put_other _ _ ne)

private theorem snapshots_index (a : Arena) (h : Heap) {xs : List Obj} {i : Nat}
    {o : Obj} (base : Nat) (atIndex : xs[i]? = some o) :
    installSnapshots a h xs base (a.snapshot (base+i)) = o := by
  induction xs generalizing i base h with
  | nil => contradiction
  | cons x xs ih =>
    simp only [installSnapshots, List.zipIdx_cons, List.foldl_cons]
    cases i with
    | zero =>
      simp at atIndex
      subst x
      exact (snapshots_before a _ xs (Nat.lt_succ_self base)).trans (put_here _ _ _)
    | succ i =>
      rw [show base + (i+1) = base + 1 + i by omega]
      exact ih _ _ atIndex

section
variable {a : Arena} {pair : Resolver} {xs : List Input} {s : Promises.State}
    {i : Nat} {x : Input}

theorem Published.value_at (p : Published a pair (.values xs) s) (hit : xs[i]? = some x) :
    (s.heap a.array).own (.index i) = some (data x.big) := by
  obtain ⟨h,layout⟩ := p.layout
  rw [layout,Answer.heap,put_here]
  exact array_index _ (by simp [hit])

theorem Published.errors (p : Published a pair (.aggregate xs) s) :
    (s.heap a.aggregate).own errorsKey =
      some {kind := .data (.ref a.array) true, enumerable := false} ∧
    s.heap a.array = arrayObject a (xs.map Input.big) := by
  obtain ⟨h,layout⟩ := p.layout
  have ne : a.array ≠ a.aggregate := (show ∀ p : Nat, p+1 ≠ p+2 by omega) a.target
  rw [layout,Answer.heap,put_here,put_other _ _ ne,put_here]
  exact ⟨rfl,rfl⟩

theorem Published.reason_at (p : Published a pair (.aggregate xs) s) (hit : xs[i]? = some x) :
    (s.heap a.array).own (.index i) = some (data x.big) := by
  rw [p.errors.2]
  exact array_index _ (by simp [hit])

theorem Published.snapshot_at (p : Published a pair (.snapshots xs) s) (hit : xs[i]? = some x) :
    (s.heap a.array).own (.index i) = some (data (.ref (a.snapshot i))) ∧
    s.heap (a.snapshot i) = x.snapshot a := by
  obtain ⟨h,layout⟩ := p.layout
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  have ne : a.snapshot i ≠ a.array := (show ∀ p : Nat, p+4+2*i ≠ p+1 by omega) a.target
  rw [layout,Answer.heap,put_here,put_other _ _ ne]
  refine ⟨array_index _ (by simp [refs,List.getElem?_range lt]),?_⟩
  have entry : (xs.map (Input.snapshot a))[i]? = some (x.snapshot a) := by simp [hit]
  have eq := snapshots_index a h 0 entry
  rw [Nat.zero_add] at eq
  exact eq

theorem Published.snapshot_rejected {n : Int} (p : Published a pair (.snapshots xs) s)
    (hit : xs[i]? = some (.reject n)) :
    let o := s.heap (a.snapshot i)
    o.own statusKey = some (data rejectedText) ∧
    o.own reasonKey = some (data (.big n)) ∧ o.own valueKey = none := by
  rw [(p.snapshot_at hit).2]
  exact ⟨rfl,rfl,rfl⟩

theorem Published.snapshot_fulfilled {n : Int} (p : Published a pair (.snapshots xs) s)
    (hit : xs[i]? = some (.plain n) ∨ xs[i]? = some (.resolve n)) :
    let o := s.heap (a.snapshot i)
    o.own statusKey = some (data fulfilledText) ∧
    o.own valueKey = some (data (.big n)) ∧ o.own reasonKey = none := by
  rcases hit with hit | hit <;> rw [(p.snapshot_at hit).2] <;> exact ⟨rfl,rfl,rfl⟩

end

theorem expected_race (x : Input) (rest : List Input) :
    expected .race (x :: rest) = some (.single x) := by
  simp [expected,List.find?_cons,wins,immediate]

theorem expected_snapshots (xs : List Input) : expected .allSettled xs = some (.snapshots xs) := by
  have quiet : Quiet .allSettled xs := by intro x _; cases x <;> rfl
  rw [expected,quiet.find]
  rfl

section
variable {ts js : List Nat} {f : File}

theorem Corresponds.results (pair : Corresponds ts js f) (x : Int) :
    ∃ t, runFile (readTS ts) f.name x = some t ∧ runFile (readJS js) f.name x = some t ∧
      Specification f.kind (f.inputs x) t := by
  obtain ⟨g,matched,correct⟩ := pair.correct
  have eq : g = f := Option.some.inj (matched.1.symm.trans pair.1)
  subst g
  obtain ⟨t,left,right,spec,_⟩ := correct x
  exact ⟨t,left,right,spec⟩

theorem Corresponds.published {x : Int} {answer : Answer} (pair : Corresponds ts js f)
    (decision : expected f.kind (f.inputs x) = some answer) :
    ∃ t cell, runFile (readTS ts) f.name x = some t ∧ runFile (readJS js) f.name x = some t ∧
      Published (arena f.elements.length) cell answer t.state ∧ t.state.jobs = [] := by
  obtain ⟨t,left,right,spec⟩ := pair.results x
  have out := spec.outcome
  rw [decision] at out
  obtain ⟨cell,p⟩ := out
  have len : (f.inputs x).length = f.elements.length := List.length_map _
  rw [len] at p
  exact ⟨t,cell,left,right,p,spec.idle⟩

theorem Corresponds.empty_race (pair : Corresponds ts js f)
    (race : f.kind = .race) (empty : f.elements = []) (x : Int) :
    ∃ t, runFile (readTS ts) f.name x = some t ∧ runFile (readJS js) f.name x = some t ∧
      PendingForever (arena 0) t := by
  obtain ⟨t,left,right,spec⟩ := pair.results x
  have out := spec.outcome
  have noItems : f.inputs x = [] := by simp [File.inputs,empty]
  rw [race,noItems] at out
  exact ⟨t,left,right,out⟩

end
end ECMA.Promises.Combinators.Source
