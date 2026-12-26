import ObjectGraphArrayCopy

/- Ordinary arrays with built-in methods, constructor and species.
   In this closed graph only array literals and array-returning methods
   use the array prototype. The reader cannot change prototypes or set
   @@isConcatSpreadable. ECMA-262 (2025) §§23.1.3.2 and 23.1.3.13. -/
namespace ECMA.Objects.Graph
open Script (Linear number constant)
open Collections (Row)
open Replay (Recorded)
open ECMA.Arrays.Sparse.RangeOps (Index)

namespace ArrayOps

def branch (s : Store) : Point Linear → Option (Option (Fields Linear))
  | .value _ => some none
  | .ref r => do
    if (s r).proto = some 0 ∧ (s r).size = none then return none
    let n ← (s r).size
    if (s r).proto = some 1 ∧ (s r).fields.map Prod.fst = (List.range n).map Key.index ∧
        (s r).fields.lookup Dense.lengthKey = none then
      return some (← chosen s r (.value (constant 0)) ((List.range n).map some))
    else none

-- Read the actual length and indexed slots from the live graph. Only
-- canonical dense layouts supplied by the reader are admitted.
def inspect : Val → Action (Option (List Row))
  | .prim _ => ret none
  | .ref r => do
    let h ← current
    if (h r).proto = some 0 then return none
    if (h r).proto = some 1 then
      let n := (h r).props.length - 1
      confirmLength r n
      return some (← collect r (.big 0) ((List.range n).map some))
    else unsupported

variable {s : Store} {p : Point Linear} {rows : Fields Linear}

theorem branch_exact {result : Option (Fields Linear)} (ok : branch s p = some result) (x : Int) :
    inspect (p.eval (number x)) (heap s x) =
      some ⟨heap s x, .ok (result.map (materialize x)), []⟩ := by
  cases p with
  | value => cases ok; rfl
  | ref r =>
    simp only [branch] at ok
    apply bind_ok (ys := []) (xs := []) (v := heap s x) (t := heap s x) rfl
    split at ok
    · rename_i ordinary
      cases ok
      rw [ite_eq_left (show (heap s x r).proto = some 0 from ordinary.1)]
      rfl
    · obtain ⟨n, size, rest⟩ := Option.bind_eq_some_iff.mp ok
      split at rest
      · rename_i valid
        obtain ⟨values, got, eq⟩ := Option.bind_eq_some_iff.mp rest
        cases eq
        have len : (s r).fields.length = n := by
          simpa using congrArg List.length valid.2.1
        have cnt : (heap s x r).props.length - 1 = n := by
          simp [heap, Cell.obj, properties, size, lengthSlot, len]
        have proto : (heap s x r).proto = some 1 := valid.1
        rw [ite_eq_right (show (heap s x r).proto ≠ some 0 by simp [proto]), ite_eq_left proto]
        simp only [cnt]
        apply bind_ok (ys := []) (length_at size valid.2.2 x)
        have h := collect_exact got x
        simp only [Point.eval, constant, number] at h
        simp at h
        exact bind_ok (ys := []) h rfl
      · contradiction

theorem inspect_logged (v : Val) : Recorded (inspect v) := by
  cases v with
  | prim => exact Replay.returned _
  | ref r =>
    apply Replay.inspect.bind
    intro h
    split
    · exact Replay.returned _
    · split
      · apply (confirm_logged r _).bind
        intro
        apply (collect_logged r _ _).bind
        exact fun _ => Replay.returned _
      · exact Replay.missing


def walk (f : Point Linear → Option (Fields Linear)) : Fields Linear → Option (Fields Linear)
  | [] => some []
  | (_, p) :: rest => do
    let a ← f p
    let b ← walk f rest
    return a ++ b

def traverse (f : Val → Action (List Row)) : List Row → Action (List Row)
  | [] => ret []
  | (_, v) :: rest => do
    let a ← f v
    let b ← traverse f rest
    ret (a ++ b)

theorem walk_exact {f : Point Linear → Option (Fields Linear)} {g : Val → Action (List Row)}
    {xs : Fields Linear} (x : Int)
    (each : ∀ p ys, f p = some ys →
      g (p.eval (number x)) (heap s x) = some ⟨heap s x, .ok (materialize x ys), []⟩)
    (ok : walk f xs = some rows) :
    traverse g (materialize x xs) (heap s x) = some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  induction xs generalizing rows with
  | nil => cases ok; rfl
  | cons pair rest ih =>
    obtain ⟨k, q⟩ := pair
    obtain ⟨first, hit, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨last, tail, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    simp only [materialize, List.map_cons, List.map_append]
    exact bind_ok (ys := []) (each _ _ hit) (bind_ok (ys := []) (ih tail) rfl)

theorem traverse_logged {f : Val → Action (List Row)} (logged : ∀ v, Recorded (f v))
    (rows : List Row) : Recorded (traverse f rows) := by
  induction rows with
  | nil => exact Replay.returned _
  | cons head _ ih =>
    obtain ⟨_, v⟩ := head
    apply (logged v).bind
    intro
    apply ih.bind
    exact fun _ => Replay.returned _

-- A validation budget is decremented only at a nested array. Exhaustion
-- rejects the expression. It never changes the requested depth.
def expand (s : Store) : Nat → Nat → Point Linear → Option (Fields Linear)
  | 0, _, p => some [(.index 0, p)]
  | depth+1, budget, p => do
    let some children ← branch s p | return [(.index 0, p)]
    let fuel+1 := budget | none
    walk (expand s depth fuel) children

def flatten : Nat → Val → Action (List Row)
  | 0, v => ret [(.index 0, v)]
  | depth+1, v => do
    let some children ← inspect v | return [(.index 0, v)]
    traverse (flatten depth) children

theorem expand_exact {depth budget : Nat} (ok : expand s depth budget p = some rows) (x : Int) :
    flatten depth (p.eval (number x)) (heap s x) =
      some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  induction depth generalizing rows budget p with
  | zero => cases ok; rfl
  | succ depth ih =>
    obtain ⟨result, read, rest⟩ := Option.bind_eq_some_iff.mp ok
    apply bind_ok (ys := []) (branch_exact read x)
    cases result with
    | none => cases rest; rfl
    | some children =>
      cases budget with
      | zero => contradiction
      | succ fuel =>
        exact walk_exact (f := expand s depth fuel) (g := flatten depth)
          (xs := children) x (fun _ _ h => ih h) rest

theorem flatten_logged (depth : Nat) (v : Val) : Recorded (flatten depth v) := by
  induction depth generalizing v with
  | zero => exact Replay.returned _
  | succ depth ih =>
    apply (inspect_logged v).bind
    intro result
    cases result with
    | none => exact Replay.returned _
    | some rows => exact traverse_logged ih rows


def args (s : Store) (env : Symbols) : List Term → Option (Fields Linear)
  | [] => some []
  | term :: rest => do
    let value ← term.reduce s env
    return (.index 0, value) :: (← args s env rest)

def evaluateArgs (x : Int) (vars : Vars Val) : List Term → Action (List Row)
  | [] => ret []
  | term :: rest => do
    let value ← term.eval x vars
    let values ← evaluateArgs x vars rest
    ret ((.index 0, value) :: values)

theorem args_exact {env : Symbols} {terms : List Term}
    (ok : args s env terms = some rows) (x : Int) :
    evaluateArgs x (concrete x env) terms (heap s x) =
      some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  induction terms generalizing rows with
  | nil => cases ok; rfl
  | cons term rest ih =>
    obtain ⟨a, got, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, later, eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    exact bind_ok (ys := []) (Term.at_input got x) (bind_ok (ys := []) (ih later) rfl)

local instance joinIndexRepr : Repr Index where
  reprPrec x prec := reprPrec x.offset prec

inductive Join where
  | concat (parts : List Term)
  | flat (depth : Index) (budget : Nat)
  deriving DecidableEq, Repr

def Join.inputs : Join → List Term
  | .concat parts => parts
  | .flat _ _ => []

-- The first expansion enumerates the receiver. Each further level is
-- one layer of nested arrays requested by flat. Concat enumerates each
-- operand exactly once and keeps arrays nested inside its elements.
def Join.levels : Join → Nat
  | .concat _ => 1
  | .flat depth _ => depth.offset.toNat + 1

def Join.budget : Join → Nat
  | .concat _ => 1
  | .flat _ n => n

def Join.runtime : Join → Nat
  | .concat _ => 1
  | .flat depth _ =>
    match depth.number.offset with
    | .integer z => z.toNat + 1
    | _ => 1

theorem Join.clipped (op : Join) : op.runtime = op.levels := by
  cases op with
  | concat => rfl
  | flat => simp only [runtime, levels, Index.exact]

def Join.items (s : Store) (env : Symbols) (src : Ref) (op : Join) : Option (Fields Linear) := do
  let values ← args s env op.inputs
  walk (expand s op.levels op.budget) ((.index 0, .ref src) :: values)

def Join.collect (x : Int) (vars : Vars Val) (src : Ref) (op : Join) : Action (List Row) := do
  let values ← evaluateArgs x vars op.inputs
  traverse (flatten op.runtime) ((.index 0, .ref src) :: values)

variable {env : Symbols} {op : Join} {src dst : Ref} {d : Delta}

theorem Join.items_exact (ok : op.items s env src = some rows) (x : Int) :
    op.collect x (concrete x env) src (heap s x) =
      some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  obtain ⟨values, got, done⟩ := Option.bind_eq_some_iff.mp ok
  rw [collect, op.clipped]
  apply bind_ok (ys := []) (args_exact got x)
  exact walk_exact (xs := (.index 0, .ref src) :: values)
    (f := expand s op.levels op.budget) (g := flatten op.levels)
    x (fun _ _ h => expand_exact h x) done

def Join.reduce (s : Store) (env : Symbols) (src dst : Ref) (op : Join) : Option Delta := do
  let raw ← op.items s env src
  let fields := reindex raw
  if src ≠ dst ∧ (s src).proto = some 1 ∧ raw.length < 4294967296 ∧
      s dst = (reserve raw.length).linear ∧ (fields.map Prod.fst).Nodup ∧
      (s dst).fields.map Prod.fst = fields.map Prod.fst then
    populate dst s fields
  else none

def Join.exec (x : Int) (vars : Vars Val) (src dst : Ref) (op : Join) : Action Val := do
  let raw ← op.collect x vars src
  fill dst (reindex raw)
  ret (.ref dst)

theorem Join.exact (ok : op.reduce s env src dst = some d) :
    Layout s d.store ∧ ∀ x, op.exec x (concrete x env) src dst (heap s x) =
      some (d.out x (.ref dst)) := by
  obtain ⟨raw, got, init⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at init
  split at init
  · obtain ⟨layout, ran⟩ := fill_exact init
    refine ⟨layout, fun x => ?_⟩
    apply bind_ok (ys := d.events x) (Join.items_exact got x)
    rw [← materialize_reindex]
    have finish := bind_ok (next := fun _ => ret (Val.ref dst)) (r := .ok (.ref dst))
      (ys := []) (u := heap d.store x) (ran x) rfl
    simp only [List.append_nil] at finish
    exact finish
  · contradiction

theorem Join.fresh (ok : op.reduce s env src dst = some d) (got : op.items s env src = some rows) :
    src ≠ dst ∧ (∀ r, r ≠ dst → d.store r = s r) ∧
    (d.store dst).size = some rows.length ∧ (d.store dst).fields = reindex rows := by
  obtain ⟨raw, items, init⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj (items.symm.trans got)
  dsimp only at init
  split at init
  · rename_i checks
    obtain ⟨fresh, _, _, target, unique, shape⟩ := checks
    refine ⟨fresh, fun _ away => initialized_elsewhere init away, ?_,
      initialized_fields init unique shape⟩
    rw [((fill_exact init).1 dst).1, target]
    simp [reserve, Cell.linear, Graph.array]
  · contradiction

theorem Join.at_index {i : Nat} {key : Key} (ok : op.reduce s env src dst = some d)
    (got : op.items s env src = some rows) (hit : rows[i]? = some (key,p)) :
    (d.store dst).fields[i]? = some (Key.index i, p) := by
  rw [(Join.fresh ok got).2.2.2]
  exact reindex_at hit


-- Concatenation preserves both input order and repeated references.
theorem walk_append {f : Point Linear → Option (Fields Linear)} {a b xs ys : Fields Linear}
    (left : walk f a = some xs) (right : walk f b = some ys) :
    walk f (a ++ b) = some (xs ++ ys) := by
  induction a generalizing xs with
  | nil => cases left; exact right
  | cons head tail ih =>
    obtain ⟨k, q⟩ := head
    obtain ⟨first, hit, rest⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨last, done, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [walk, hit, ih done]

theorem walk_zero (s : Store) (fuel : Nat) (xs : Fields Linear) :
    walk (expand s 0 fuel) xs = some (xs.map fun kv => (Key.index 0, kv.2)) := by
  induction xs with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨k,q⟩ := head
    rw [walk, ih]
    rfl

theorem expand_once (array : branch s p = some (some rows)) :
    expand s 1 1 p = some (rows.map fun kv => (Key.index 0, kv.2)) := by
  rw [expand, array]
  exact walk_zero s 0 rows

theorem expand_leaf (leaf : branch s p = some none) (depth fuel : Nat) :
    expand s depth fuel p = some [(.index 0, p)] := by
  cases depth with
  | zero => rfl
  | succ n => rw [expand, leaf]; rfl

end ArrayOps

end ECMA.Objects.Graph
