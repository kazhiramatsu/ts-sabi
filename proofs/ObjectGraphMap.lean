import ObjectGraphPatch

/- ECMA-262 (2025) §§23.1.3.13.1, 14 and 21. Unary expression-bodied
   arrows on dense ordinary arrays. The callback only reads its element
   and captured bindings. It cannot observe the result array during its
   construction, or change the receiver. Every index exists and is read
   immediately before its callback. flatMap expands exactly one level. -/
namespace ECMA.Objects.Graph
open Script (Linear number)
open Collections (Row)

namespace ArrayOps

inductive Projection where
  | single (value : Term)
  | flatten (value : Term)
  -- An array literal passed straight to FlattenIntoArray cannot escape.
  -- Evaluate its elements in order, retaining their individual identities.
  | literal (values : List Term)
  deriving DecidableEq, Repr

structure Mapper where
  slot : Nat
  projection : Projection
  deriving DecidableEq, Repr

def Projection.project (s : Store) (env : Symbols) : Projection → Option (Fields Linear)
  | .single term => do return [(.index 0, ← term.reduce s env)]
  | .flatten term => do expand s 1 1 (← term.reduce s env)
  | .literal terms => args s env terms

def Projection.call (x : Int) (vars : Vars Val) : Projection → Action (List Row)
  | .single term => do return [(.index 0, ← term.eval x vars)]
  | .flatten term => do ArrayOps.flatten 1 (← term.eval x vars)
  | .literal terms => evaluateArgs x vars terms

variable {s : Store} {env : Symbols} {p : Point Linear} {rows : Fields Linear}
    {src dst : Ref} {op : Mapper} {indices : List Nat} {d : Delta} {n : Nat}

theorem Projection.exact {body : Projection} (ok : body.project s env = some rows) (x : Int) :
    body.call x (concrete x env) (heap s x) =
      some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  cases body with
  | single term =>
    obtain ⟨v, h, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact bind_ok (ys := []) (term.at_input h x) rfl
  | flatten term =>
    obtain ⟨v, h, flat⟩ := Option.bind_eq_some_iff.mp ok
    exact bind_ok (ys := []) (term.at_input h x) (expand_exact flat x)
  | literal _ => exact args_exact ok x

def Mapper.project (s : Store) (env : Symbols) (v : Point Linear) (op : Mapper) :=
  op.projection.project s (bindVar env op.slot v)

def Mapper.call (x : Int) (vars : Vars Val) (v : Val) (op : Mapper) :=
  op.projection.call x (bindVar vars op.slot v)

theorem Mapper.call_at (ok : op.project s env p = some rows) (x : Int) :
    op.call x (concrete x env) (p.eval (number x)) (heap s x) =
      some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  rw [call, ← concrete_bind]
  exact Projection.exact ok x

def Mapper.items (s : Store) (env : Symbols) (src : Ref) (op : Mapper) :
    List Nat → Option (Fields Linear)
  | [] => some []
  | i :: tail => do
    let v ← read s src i
    let head ← op.project s env v
    let rest ← op.items s env src tail
    return head ++ rest

def Mapper.visit (x : Int) (vars : Vars Val) (src : Ref) (op : Mapper) :
    List Nat → Action (List Row)
  | [] => ret []
  | i :: tail => do
    let v ← get src (.index i)
    let head ← op.call x vars v
    let rest ← op.visit x vars src tail
    ret (head ++ rest)

theorem Mapper.visit_at (ok : op.items s env src indices = some rows) (x : Int) :
    op.visit x (concrete x env) src indices (heap s x) =
      some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  induction indices generalizing rows with
  | nil => cases ok; rfl
  | cons i tail ih =>
    obtain ⟨v, got, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨first, call, later⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨last, rest, eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    simp only [materialize, List.map_append]
    exact bind_ok (ys := []) (get_value x got)
      (bind_ok (ys := []) (Mapper.call_at call x) (bind_ok (ys := []) (ih rest) rfl))

def Mapper.reduce (s : Store) (env : Symbols) (src dst : Ref) (n : Nat) (op : Mapper) :
    Option Delta := do
  let raw ← op.items s env src (List.range n)
  if src ≠ dst ∧ (s src).size = some n ∧ (s src).fields.lookup Dense.lengthKey = none ∧
      (s src).proto = some 1 ∧ (s src).fields.map Prod.fst = (List.range n).map Key.index ∧
      raw.length < 4294967296 ∧ s dst = (reserve raw.length).linear ∧
      (s dst).fields.map Prod.fst = (reindex raw).map Prod.fst then
    populate dst s (reindex raw)
  else none

def Mapper.exec (x : Int) (vars : Vars Val) (src dst : Ref) (n : Nat) (op : Mapper) :
    Action Val := do
  confirmLength src n
  let raw ← op.visit x vars src (List.range n)
  fill dst (reindex raw)
  ret (.ref dst)

theorem Mapper.exact (ok : op.reduce s env src dst n = some d) :
    Layout s d.store ∧ ∀ x, op.exec x (concrete x env) src dst n (heap s x) =
      some (d.out x (.ref dst)) := by
  obtain ⟨raw, got, init⟩ := Option.bind_eq_some_iff.mp ok
  split at init
  · rename_i valid
    obtain ⟨layout, ran⟩ := fill_exact init
    refine ⟨layout, fun x => ?_⟩
    apply bind_ok (ys := d.events x) (length_at valid.2.1 valid.2.2.1 x)
    apply bind_ok (ys := d.events x) (Mapper.visit_at got x)
    rw [← materialize_reindex]
    have finish := bind_ok (next := fun _ => ret (Val.ref dst)) (r := .ok (.ref dst))
      (ys := []) (u := heap d.store x) (ran x) rfl
    simp only [List.append_nil] at finish
    exact finish
  · contradiction

theorem Mapper.fresh (ok : op.reduce s env src dst n = some d) :
    src ≠ dst ∧ (∀ r, r ≠ dst → d.store r = s r) ∧
    ∃ raw, op.items s env src (List.range n) = some raw ∧
      (d.store dst).size = some raw.length ∧ (d.store dst).fields = reindex raw := by
  obtain ⟨raw, got, init⟩ := Option.bind_eq_some_iff.mp ok
  split at init
  · rename_i checks
    obtain ⟨fresh, _, _, _, _, _, target, shape⟩ := checks
    refine ⟨fresh, fun _ away => initialized_elsewhere init away, raw, got, ?_,
      initialized_fields init (rebase_unique 0 raw) shape⟩
    rw [((fill_exact init).1 dst).1, target]
    simp [reserve, Cell.linear, Graph.array]
  · contradiction

theorem Mapper.split_at {left right : List Nat}
    (ok : op.items s env src (left ++ right) = some rows) :
    ∃ a b, op.items s env src left = some a ∧ op.items s env src right = some b ∧
      rows = a ++ b := by
  induction left generalizing rows with
  | nil => exact ⟨[], rows, rfl, ok, rfl⟩
  | cons i tail ih =>
    obtain ⟨v, got, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨first, call, later⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨last, rest, eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    obtain ⟨a, b, ha, hb, eq⟩ := ih rest
    exact ⟨first ++ a, b, by simp [items, got, call, ha], hb, by rw [eq, List.append_assoc]⟩

-- Each callback contributes a contiguous interval, including the
-- possibility of an empty interval. A non-empty result is not required.
theorem Mapper.contribution {i : Nat} (ok : op.reduce s env src dst n = some d)
    (bound : i < n) :
    ∃ before element group, op.items s env src (List.range i) = some before ∧
      read s src i = some element ∧ op.project s env element = some group ∧
      ∀ j k p, group[j]? = some (k,p) →
        (d.store dst).fields[before.length + j]? = some (.index (before.length + j), p) := by
  obtain ⟨_, _, raw, values, _, shape⟩ := Mapper.fresh ok
  have decomposition := List.take_append_drop i (List.range n)
  rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt bound),
    List.drop_eq_getElem_cons (by simpa using bound : i < (List.range n).length),
    List.getElem_range] at decomposition
  rw [← decomposition] at values
  obtain ⟨before, after, hb, ha, eq⟩ := Mapper.split_at values
  obtain ⟨v, source, more⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨head, contribution, later⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨tail, _, last⟩ := Option.bind_eq_some_iff.mp later
  cases last
  refine ⟨before, v, head, hb, source, contribution, ?_⟩
  intro j key item hit
  have inside := (List.getElem?_eq_some_iff.mp hit).choose
  rw [shape, eq]
  apply reindex_at (k := key)
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left inside]
  exact hit

theorem Mapper.map_length {term : Term} (body : op.projection = .single term)
    (ok : op.items s env src indices = some rows) : rows.length = indices.length := by
  induction indices generalizing rows with
  | nil => cases ok; rfl
  | cons i tail ih =>
    obtain ⟨v, _, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨head, first, later⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rest, last, eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    rw [Mapper.project, body] at first
    obtain ⟨_, _, set⟩ := Option.bind_eq_some_iff.mp first
    cases set
    simpa using ih last

theorem Mapper.map_at {i : Nat} {term : Term} (body : op.projection = .single term)
    (ok : op.reduce s env src dst n = some d) (bound : i < n) :
    (d.store dst).size = some n ∧ ∃ v out,
      read s src i = some v ∧ term.reduce s (bindVar env op.slot v) = some out ∧
      (d.store dst).fields[i]? = some (.index i, out) := by
  obtain ⟨_, _, raw, values, size, _⟩ := Mapper.fresh ok
  rw [Mapper.map_length body values, List.length_range] at size
  obtain ⟨before, v, group, hb, source, projection, inside⟩ := Mapper.contribution ok bound
  rw [Mapper.map_length body hb, List.length_range] at inside
  rw [Mapper.project, body] at projection
  obtain ⟨out, result, eq⟩ := Option.bind_eq_some_iff.mp projection
  cases eq
  exact ⟨size, v, out, source, result, inside 0 (.index 0) out rfl⟩

end ArrayOps

end ECMA.Objects.Graph
