import ObjectGraphMap

/- ECMA-262 (2025) §23.1.3.15. forEach over an ordinary dense array.
   The iteration range and receiver are captured once. A new callback
   binding receives the live value at each index. Assignments within
   a callback can redirect future reads and mutate captured variables. -/
namespace ECMA.Objects.Graph
open Script (Linear number)

-- Lexical writes affect the environment only. A local binding of a
-- reference shares the same object until that binding is reassigned.
structure Frame where
  delta : Delta
  vars : Symbols

def Frame.out (d : Frame) (x : Int) := d.delta.out x (concrete x d.vars)

theorem continue_env {d : Delta} {x : Int} {s : Store} {v : α} {a : Action α}
    (ran : a (heap s x) = some (d.out x v)) (env : Symbols) :
    (a >>= fun _ => ret (concrete x env)) (heap s x) = some (d.out x (concrete x env)) := by
  have step := bind_ok (next := fun _ => ret (concrete x env)) (r := .ok (concrete x env))
    (ys := []) (u := heap d.store x) ran rfl
  simp only [List.append_nil] at step
  exact step

-- Simple lexical and property writes are shared by full graph
-- statements and expression/block bodies of synchronous callbacks.
inductive Update where
  | bind (id : Nat) (rhs : Term)
  | set (target : Path) (k : Key) (rhs : Term)
  deriving DecidableEq, Repr

def Update.reduce (s : Store) (env : Symbols) : Update → Option Frame
  | .bind id rhs => do
    let value ← rhs.reduce s env
    return ⟨.keep s, bindVar env id value⟩
  | .set target k rhs => do
    let r ← target.address s env
    let value ← rhs.reduce s env
    return ⟨← write s r k value, env⟩

def Update.exec (x : Int) (vars : Vars Val) : Update → Action (Vars Val)
  | .bind id rhs => do
    let value ← rhs.eval x vars
    ret (bindVar vars id value)
  | .set target k rhs => do
    let r ← target.receiver vars
    let value ← rhs.eval x vars
    Graph.set r k value
    ret vars

variable {s : Store} {env : Symbols} {d : Frame} {update : Update} {body : List Update}

theorem Update.exact (ok : update.reduce s env = some d) :
    Layout s d.delta.store ∧ ∀ x, update.exec x (concrete x env) (heap s x) = some (d.out x) := by
  cases update with
  | bind id rhs =>
    obtain ⟨v, value, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    refine ⟨Layout.refl _, fun x => ?_⟩
    simp only [Frame.out, concrete_bind]
    exact bind_ok (ys := []) (Term.at_input value x) rfl
  | set target k rhs =>
    obtain ⟨r, lhs, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v, value, more⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨delta, wrote, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    refine ⟨write_layout wrote, fun x => ?_⟩
    apply bind_ok (ys := delta.events x) (Path.address_at lhs x)
    apply bind_ok (ys := delta.events x) (Term.at_input value x)
    exact continue_env (set_value x wrote) env

def Update.steps (s : Store) (env : Symbols) : List Update → Option Frame
  | [] => some ⟨Delta.keep s, env⟩
  | u :: rest => do
    let a ← u.reduce s env
    let b ← Update.steps a.delta.store a.vars rest
    return ⟨a.delta.thenDo b.delta, b.vars⟩

def Update.run (x : Int) (vars : Vars Val) : List Update → Action (Vars Val)
  | [] => ret vars
  | u :: rest => do
    let next ← u.exec x vars
    Update.run x next rest

theorem Update.steps_exact (ok : Update.steps s env body = some d) :
    Layout s d.delta.store ∧ ∀ x, Update.run x (concrete x env) body (heap s x) = some (d.out x) := by
  induction body generalizing s env d with
  | nil => cases ok; exact ⟨Layout.refl _, fun _ => rfl⟩
  | cons u rest ih =>
    obtain ⟨a, first, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, later, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨u, head⟩ := Update.exact first
    obtain ⟨v, tail⟩ := ih later
    exact ⟨u.trans v, fun x => bind_ok (head x) (tail x)⟩

def restore (slot : Nat) (outer inner : Vars α) : Vars α :=
  fun j => if j = slot then outer j else inner j

@[simp] theorem concrete_restore (x : Int) (slot : Nat) (outer inner : Symbols) :
    concrete x (restore slot outer inner) = restore slot (concrete x outer) (concrete x inner) := by
  funext j
  by_cases h : j = slot <;> simp [restore, concrete, h]

namespace ArrayOps

structure Each where
  slot : Nat
  body : List Update
  deriving DecidableEq, Repr

def Each.steps (s : Store) (env : Symbols) (src : Ref) (op : Each) : List Nat → Option Frame
  | [] => some ⟨Delta.keep s, env⟩
  | i :: tail => do
    let v ← read s src i
    let a ← Update.steps s (bindVar env op.slot v) op.body
    let b ← op.steps a.delta.store (restore op.slot env a.vars) src tail
    return ⟨a.delta.thenDo b.delta, b.vars⟩

def Each.visit (x : Int) (vars : Vars Val) (src : Ref) (op : Each) :
    List Nat → Action (Vars Val)
  | [] => ret vars
  | i :: tail => do
    let v ← get src (.index i)
    let changed ← Update.run x (bindVar vars op.slot v) op.body
    op.visit x (restore op.slot vars changed) src tail

variable {op : Each} {src : Ref} {indices : List Nat} {n : Nat}

theorem Each.visit_at (ok : op.steps s env src indices = some d) :
    Layout s d.delta.store ∧ ∀ x, op.visit x (concrete x env) src indices (heap s x) =
      some (d.out x) := by
  induction indices generalizing s env d with
  | nil => cases ok; exact ⟨Layout.refl _, fun _ => rfl⟩
  | cons i tail ih =>
    obtain ⟨v, got, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a, first, later⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨b, rest, eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    obtain ⟨u, head⟩ := Update.steps_exact first
    obtain ⟨t, final⟩ := ih rest
    refine ⟨u.trans t, fun x => ?_⟩
    apply bind_ok (ys := a.delta.events x ++ b.delta.events x) (get_value x got)
    have start := head x
    have next := final x
    rw [concrete_bind] at start
    rw [concrete_restore] at next
    exact bind_ok start next

def Each.reduce (s : Store) (env : Symbols) (src : Ref) (n : Nat) (op : Each) :
    Option Frame :=
  if (s src).size = some n ∧ (s src).fields.lookup Dense.lengthKey = none ∧
      (s src).proto = some 1 ∧ (s src).fields.map Prod.fst = (List.range n).map Key.index then
    op.steps s env src (List.range n)
  else none

-- The call returns undefined. Its caller still sees all changes to
-- the outer bindings and to objects, including writes to this array.
def Each.invoke (x : Int) (vars : Vars Val) (src : Ref) (n : Nat) (op : Each) :
    Action (Vars Val × Val) := do
  confirmLength src n
  let final ← op.visit x vars src (List.range n)
  ret (final, Val.undef)

def Each.exec (x : Int) (vars : Vars Val) (src : Ref) (n : Nat) (op : Each) :
    Action (Vars Val) := do
  let (final, _) ← op.invoke x vars src n
  ret final

theorem Each.invoked (ok : op.reduce s env src n = some d) :
    Layout s d.delta.store ∧ ∀ x, op.invoke x (concrete x env) src n (heap s x) =
      some (d.delta.out x (concrete x d.vars, Val.undef)) := by
  unfold Each.reduce at ok
  split at ok
  · rename_i valid
    obtain ⟨layout, ran⟩ := Each.visit_at ok
    refine ⟨layout, fun x => ?_⟩
    apply bind_ok (ys := d.delta.events x) (length_at valid.1 valid.2.1 x)
    have done := bind_ok (next := fun vars => ret (vars, Val.undef))
      (r := .ok (concrete x d.vars, Val.undef)) (ys := []) (u := heap d.delta.store x) (ran x) rfl
    simp only [List.append_nil] at done
    exact done
  · contradiction

theorem Each.exact (ok : op.reduce s env src n = some d) :
    Layout s d.delta.store ∧ ∀ x, op.exec x (concrete x env) src n (heap s x) =
      some (d.out x) := by
  obtain ⟨layout, ran⟩ := Each.invoked ok
  refine ⟨layout, fun x => ?_⟩
  have done := bind_ok (next := fun result => ret result.1) (r := .ok (concrete x d.vars))
    (ys := []) (u := heap d.delta.store x) (ran x) rfl
  simp only [List.append_nil] at done
  exact done

theorem Each.no_leak (ok : op.steps s env src indices = some d) :
    d.vars op.slot = env op.slot := by
  induction indices generalizing s env d with
  | nil => cases ok; rfl
  | cons i tail ih =>
    obtain ⟨v, _, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a, _, later⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨b, rest, eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    simpa [restore] using ih rest

theorem Each.split_at {left right : List Nat} (ok : op.steps s env src (left ++ right) = some d) :
    ∃ a b, op.steps s env src left = some a ∧ op.steps a.delta.store a.vars src right = some b ∧
      d = ⟨a.delta.thenDo b.delta, b.vars⟩ := by
  induction left generalizing s env d with
  | nil =>
    refine ⟨⟨Delta.keep s, env⟩, d, rfl, ok, ?_⟩
    simp [Delta.keep, Delta.thenDo]
  | cons i tail ih =>
    obtain ⟨v, got, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a, first, later⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨b, rest, eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    obtain ⟨before, after, hb, ha, eq⟩ := ih rest
    refine ⟨⟨a.delta.thenDo before.delta, before.vars⟩, after, ?_, ha, ?_⟩
    · simp [steps, got, first, hb]
    · rw [eq]
      simp [Delta.thenDo, List.append_assoc]

-- Observation at index i, including the exact prefix of the write log.
-- The argument comes from the store after [0,i), not the initial array.
theorem Each.live {i : Nat} (ok : op.reduce s env src n = some d) (bound : i < n) :
    ∃ before element step after,
      op.steps s env src (List.range i) = some before ∧
      read before.delta.store src i = some element ∧
      Update.steps before.delta.store (bindVar before.vars op.slot element) op.body = some step ∧
      op.steps step.delta.store (restore op.slot before.vars step.vars) src
        ((List.range n).drop (i+1)) = some after ∧
      d.vars = after.vars ∧ d.delta.store = after.delta.store ∧
      ∀ x, d.delta.events x = before.delta.events x ++ step.delta.events x ++ after.delta.events x := by
  unfold Each.reduce at ok
  split at ok
  · have decomposition := List.take_append_drop i (List.range n)
    rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt bound),
      List.drop_eq_getElem_cons (by simpa using bound : i < (List.range n).length),
      List.getElem_range] at decomposition
    rw [← decomposition] at ok
    obtain ⟨before, tail, hb, ht, eq⟩ := Each.split_at ok
    obtain ⟨v, got, more⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨a, first, later⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨b, rest, last⟩ := Option.bind_eq_some_iff.mp later
    cases last
    subst d
    exact ⟨before, v, a, b, hb, got, first, rest, rfl, rfl,
      fun _ => (List.append_assoc _ _ _).symm⟩
  · contradiction

end ArrayOps

def Update.binds (id : Nat) : Update → Bool
  | .bind slot _ => id == slot
  | .set .. => false

theorem Update.kept {id : Nat} (ok : Update.steps s env body = some d)
    (free : ∀ u ∈ body, u.binds id = false) : d.vars id = env id := by
  induction body generalizing s env d with
  | nil => cases ok; rfl
  | cons u tail ih =>
    obtain ⟨a, first, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, last, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have kept := ih last (fun v h => free v (List.mem_cons_of_mem _ h))
    have unbound := free u List.mem_cons_self
    refine kept.trans ?_
    cases u with
    | bind slot rhs =>
      obtain ⟨v, _, set⟩ := Option.bind_eq_some_iff.mp first
      cases set
      have ne : id ≠ slot := by simpa [binds] using unbound
      simp [bindVar, ne]
    | set target k rhs =>
      obtain ⟨r, _, rest⟩ := Option.bind_eq_some_iff.mp first
      obtain ⟨v, _, more⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨delta, _, set⟩ := Option.bind_eq_some_iff.mp more
      cases set
      rfl

namespace ArrayOps

theorem Each.kept {op : Each} {src : Ref} {indices : List Nat} {id : Nat}
    (ok : op.steps s env src indices = some d)
    (free : ∀ u ∈ op.body, u.binds id = false) : d.vars id = env id := by
  by_cases same : id = op.slot
  · subst id; exact Each.no_leak ok
  induction indices generalizing s env d with
  | nil => cases ok; rfl
  | cons i tail ih =>
    obtain ⟨v, _, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a, first, later⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨b, rest, eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    refine (ih rest).trans ?_
    simpa [restore, same, bindVar] using Update.kept first free

end ArrayOps

end ECMA.Objects.Graph
