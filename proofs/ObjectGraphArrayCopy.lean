import ObjectGraphRange

/- Copying methods for dense arrays with the standard constructor,
   species and indexed prototype behavior. ECMA-262 (2025) §§23.1.3.28,
   33 and 36. The new array slots are private, whereas the object
   identities stored in those slots are shared. -/
namespace ECMA.Objects.Graph
open Script (Linear number)
open ECMA.Arrays.Sparse
open ECMA.Arrays.Sparse.RangeOps (Index)
open Collections (Row)
open Replay (Recorded)

namespace ArrayOps

local instance copyIndexRepr : Repr Index where
  reprPrec x prec := reprPrec x.offset prec

inductive Copy where
  | toReversed
  | slice (first : Index) (last : Option Index)
  | replace (atPos : Index) (value : Term)
  deriving DecidableEq, Repr

def Copy.argument : Copy → Term
  | .replace _ v => v
  | _ => .arith (.lit 0)

-- A replacement has no source read at that position.
def reversed (n : Nat) : List (Option Nat) :=
  (List.range n).map fun i => some (n - 1 - i)

def window (start stop : Nat) : List (Option Nat) :=
  (List.range (stop-start)).map fun i => some (start + i)

def withIndex (n : Nat) (index : Int) : Option Nat :=
  let actual := if index < 0 then (n : Int) + index else index
  if 0 ≤ actual ∧ actual < n then some actual.toNat else none

def replacing (n j : Nat) : List (Option Nat) :=
  (List.range n).map fun i => if i = j then none else some i

def Copy.plan (n : Nat) : Copy → Option (List (Option Nat))
  | .toReversed => some (reversed n)
  | .slice lo hi => some (window (lo.position n) (RangeOps.stopAt n hi))
  | .replace pos _ => (withIndex n pos.offset).map (replacing n)

def Copy.runtime (n : Nat) : Copy → Option (List (Option Nat))
  | .toReversed => some (reversed n)
  | .slice lo hi => some (window (Splice.startIndex n lo.number)
      (RangeOps.endIndex n (hi.map Index.number)))
  | .replace pos _ =>
    match pos.number.offset with
    | .integer i => (withIndex n i).map (replacing n)
    | _ => none

theorem Copy.clipped (op : Copy) (n : Nat) : op.runtime n = op.plan n := by
  cases op with
  | toReversed => rfl
  | slice => simp only [runtime, plan, Index.clipped, RangeOps.stop_clipped]
  | replace => simp only [runtime, plan, Index.exact]

theorem reversed_at {n i : Nat} (inside : i < n) :
    (reversed n)[i]? = some (some (n-1-i)) := by
  rw [reversed, List.getElem?_map, List.getElem?_range inside]
  rfl

theorem window_at {lo hi i : Nat} (inside : lo+i < hi) :
    (window lo hi)[i]? = some (some (lo+i)) := by
  rw [window, List.getElem?_map, List.getElem?_range (show i < hi-lo by omega)]
  rfl

theorem replacing_at {n i : Nat} (j : Nat) (inside : i < n) :
    (replacing n j)[i]? = some (if i = j then none else some i) := by
  rw [replacing, List.getElem?_map, List.getElem?_range inside]
  rfl

theorem invalid_with_iff (n : Nat) (index : Int) :
    withIndex n index = none ↔ index < -(n : Int) ∨ (n : Int) ≤ index := by
  unfold withIndex
  dsimp only
  split <;> split <;> simp <;> omega


def chosen (s : Store) (src : Ref) (v : Point Linear) :
    List (Option Nat) → Option (Fields Linear)
  | [] => some []
  | i :: rest => do
    let value ← select s src v i
    return (.index 0, value) :: (← chosen s src v rest)

def pick (src : Ref) (v : Val) : Option Nat → Action Val
  | none => ret v
  | some i => get src (.index i)

def collect (src : Ref) (v : Val) : List (Option Nat) → Action (List Row)
  | [] => ret []
  | i :: rest => do
    let value ← pick src v i
    let tail ← collect src v rest
    ret ((.index 0, value) :: tail)

variable {s : Store} {src dst : Ref} {n : Nat} {v p : Point Linear} {routes : List (Option Nat)}
  {rows : Fields Linear} {env : Symbols} {op : Copy} {d : Delta}

theorem pick_exact {i : Option Nat} (ok : select s src v i = some p) (x : Int) :
    pick src (v.eval (number x)) i (heap s x) =
      some ⟨heap s x, .ok (p.eval (number x)), []⟩ := by
  cases i with
  | none => cases ok; rfl
  | some j => exact get_value x ok

theorem collect_exact (ok : chosen s src v routes = some rows) (x : Int) :
    collect src (v.eval (number x)) routes (heap s x) =
      some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  induction routes generalizing rows with
  | nil => cases ok; rfl
  | cons i tail ih =>
    obtain ⟨value, read, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨values, later, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact bind_ok (ys := []) (pick_exact read x) (bind_ok (ys := []) (ih later) rfl)

theorem chosen_length (ok : chosen s src v routes = some rows) : rows.length = routes.length := by
  induction routes generalizing rows with
  | nil => cases ok; rfl
  | cons i tail ih =>
    obtain ⟨value, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨values, later, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact congrArg Nat.succ (ih later)

theorem chosen_at {i : Nat} {origin : Option Nat} (ok : chosen s src v routes = some rows)
    (index : routes[i]? = some origin) (value : select s src v origin = some p) :
    rows[i]? = some (.index 0, p) := by
  induction routes generalizing rows i with
  | nil => contradiction
  | cons j tail ih =>
    obtain ⟨first, head, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨values, later, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    cases i with
    | zero =>
      cases index
      cases Option.some.inj (head.symm.trans value)
      rfl
    | succ i => exact ih (i := i) later index

theorem collect_logged (src : Ref) (v : Val) (routes : List (Option Nat)) :
    Recorded (collect src v routes) := by
  induction routes with
  | nil => exact Replay.returned _
  | cons i rest ih =>
    have read : Recorded (pick src v i) := by
      cases i with
      | none => exact Replay.returned _
      | some j => exact Replay.get_logged Script.no_hooks_logged 1 src _ _
    apply read.bind
    intro
    apply ih.bind
    exact fun _ => Replay.returned _


def reserve (length : Nat) := Graph.array (List.replicate length
  (Point.value (Locals.Expr.lit 0)))

def Copy.reduce (s : Store) (env : Symbols) (src dst : Ref) (n : Nat) (op : Copy) : Option Delta := do
  let v ← op.argument.reduce s env
  let routes ← op.plan n
  let raw ← chosen s src v routes
  let fields := reindex raw
  if src ≠ dst ∧ (s src).proto = some 1 ∧ (s src).size = some n ∧
      (s src).fields.map Prod.fst = (List.range n).map Key.index ∧
      (s src).fields.lookup Dense.lengthKey = none ∧ s dst = (reserve routes.length).linear ∧
      (fields.map Prod.fst).Nodup ∧ (s dst).fields.map Prod.fst = fields.map Prod.fst then
    populate dst s fields
  else none

def Copy.exec (x : Int) (vars : Vars Val) (src dst : Ref) (n : Nat) (op : Copy) : Action Val := do
  let value ← op.argument.eval x vars
  confirmLength src n
  let some routes := op.runtime n | abrupt (.error .rangeError)
  let raw ← collect src value routes
  fill dst (reindex raw)
  ret (.ref dst)

theorem Copy.exact (ok : op.reduce s env src dst n = some d) :
    Layout s d.store ∧ ∀ x, op.exec x (concrete x env) src dst n (heap s x) =
      some (d.out x (.ref dst)) := by
  obtain ⟨v, arg, r⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨routes, plan, rest⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨rows, got, init⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at init
  split at init
  · rename_i checks
    obtain ⟨_, _, size, _, hidden, _⟩ := checks
    obtain ⟨layout, ran⟩ := fill_exact init
    refine ⟨layout, fun x => ?_⟩
    simp only [exec, op.clipped, plan]
    apply bind_ok (ys := d.events x) (Term.at_input arg x)
    apply bind_ok (ys := d.events x) (length_at size hidden x)
    apply bind_ok (ys := d.events x) (collect_exact got x)
    rw [← materialize_reindex]
    have finish := bind_ok (next := fun _ => ret (Val.ref dst)) (r := .ok (.ref dst))
      (ys := []) (u := heap d.store x) (ran x) rfl
    simp only [List.append_nil] at finish
    exact finish
  · contradiction

theorem Copy.fresh (ok : op.reduce s env src dst n = some d) :
    src ≠ dst ∧ (∀ r, r ≠ dst → d.store r = s r) ∧
    ∃ value indices raw, op.argument.reduce s env = some value ∧ op.plan n = some indices ∧
      chosen s src value indices = some raw ∧ (d.store dst).size = some indices.length ∧
      (d.store dst).fields = reindex raw := by
  obtain ⟨v, arg, r⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨routes, plan, rest⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨rows, got, init⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at init
  split at init
  · rename_i checks
    obtain ⟨fresh, _, _, _, _, target, unique, shape⟩ := checks
    refine ⟨fresh, fun _ away => initialized_elsewhere init away, v, routes, rows,
      arg, plan, got, ?_, initialized_fields init unique shape⟩
    rw [((fill_exact init).1 dst).1, target]
    simp [reserve, Cell.linear, Graph.array]
  · contradiction

theorem Copy.at_index {i : Nat} {origin : Option Nat}
    (ok : op.reduce s env src dst n = some d) (arg : op.argument.reduce s env = some v)
    (plan : op.plan n = some routes) (index : routes[i]? = some origin)
    (selected : select s src v origin = some p) :
    (d.store dst).fields[i]? = some (Key.index i, p) := by
  obtain ⟨_, _, value, indices, rows, got, planned, chosen, _, fields⟩ := Copy.fresh ok
  obtain rfl := Option.some.inj (got.symm.trans arg)
  obtain rfl := Option.some.inj (planned.symm.trans plan)
  rw [fields]
  exact reindex_at (chosen_at chosen index selected)

-- An out-of-range index fails before any element read or destination
-- write. Normal-return certificates deliberately exclude this case.
theorem with_range_error {pos : Index} {term : Term} (arg : term.reduce s env = some v)
    (size : (s src).size = some n) (absent : (s src).fields.lookup Dense.lengthKey = none)
    (outside : pos.offset < -(n : Int) ∨ (n : Int) ≤ pos.offset) (x : Int) :
    (Copy.replace pos term).exec x (concrete x env) src dst n (heap s x) =
      some ⟨heap s x, .error (.error .rangeError), []⟩ := by
  simp only [Copy.exec, Copy.clipped, Copy.plan, (invalid_with_iff ..).mpr outside, Option.map_none]
  exact bind_ok (ys := []) (Term.at_input arg x) (bind_ok (ys := []) (length_at size absent x) rfl)

end ArrayOps

end ECMA.Objects.Graph
