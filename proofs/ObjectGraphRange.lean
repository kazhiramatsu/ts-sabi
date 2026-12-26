import ObjectGraphFresh
import EcmaArrayRangeSymbolic

/- Dense, writable arrays with intact Array.prototype methods.
   ECMA-262 (2025) §§23.1.3.4, 7 and 26. Each operation reads from
   the current object and writes through its ordinary data properties.
   The fill operand is captured once, even if it aliases the array. -/
namespace ECMA.Objects.Graph
open Script (Linear number no_hooks_logged)
open ECMA.Arrays.Sparse
open ECMA.Arrays.Sparse.RangeOps (Index)
open Replay (Recorded)

namespace ArrayOps

inductive Edit where
  | swap (low high : Nat)
  | copy (source dest : Nat)
  | fill (i : Nat)
  deriving DecidableEq, Repr

-- A swap reads both positions before committing either write.
def Edit.reduce (s : Store) (r : Ref) (v : Point Linear) : Edit → Option Delta
  | .swap low high => do
    let a ← (s r).fields.lookup (.index low)
    let b ← (s r).fields.lookup (.index high)
    let first ← write s r (.index low) b
    let last ← write first.store r (.index high) a
    return first.thenDo last
  | .copy i j => do
    let a ← (s r).fields.lookup (.index i)
    write s r (.index j) a
  | .fill i => write s r (.index i) v

def Edit.exec (r : Ref) (v : Val) : Edit → Action Unit
  | .swap low high => do
    let a ← get r (.index low)
    let b ← get r (.index high)
    set r (.index low) b
    set r (.index high) a
  | .copy i j => do set r (.index j) (← get r (.index i))
  | .fill i => set r (.index i) v

def edits (s : Store) (r : Ref) (v : Point Linear) : List Edit → Option Delta
  | [] => some (.keep s)
  | op :: rest => do
    let first ← op.reduce s r v
    let last ← edits first.store r v rest
    return first.thenDo last

def perform (r : Ref) (v : Val) : List Edit → Action Unit
  | [] => ret ()
  | op :: rest => do
    op.exec r v
    perform r v rest

variable {s : Store} {r : Ref} {v : Point Linear} {d : Delta} {ops : List Edit}

theorem Edit.exact {op : Edit} (ok : op.reduce s r v = some d) :
    Layout s d.store ∧ ∀ x, op.exec r (v.eval (number x)) (heap s x) = some (d.out x ()) := by
  cases op with
  | fill i => exact ⟨write_layout ok, fun x => set_value x ok⟩
  | copy i j =>
    obtain ⟨a, found, sent⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨write_layout sent, fun x =>
      bind_ok (ys := d.events x) (get_value x found) (set_value x sent)⟩
  | swap low high =>
    obtain ⟨a, left, l⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, right, h⟩ := Option.bind_eq_some_iff.mp l
    obtain ⟨first, one, last⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨second, two, eq⟩ := Option.bind_eq_some_iff.mp last
    cases eq
    refine ⟨Layout.trans (write_layout one) (write_layout (d := second) two), fun x => ?_⟩
    apply bind_ok (ys := first.events x ++ second.events x) (get_value x left)
    apply bind_ok (ys := first.events x ++ second.events x) (get_value x right)
    exact bind_ok (set_value x one) (set_value x two)

theorem edits_exact (ok : edits s r v ops = some d) :
    Layout s d.store ∧ ∀ x, perform r (v.eval (number x)) ops (heap s x) = some (d.out x ()) := by
  induction ops generalizing s d with
  | nil => cases ok; exact ⟨Layout.refl _, fun _ => rfl⟩
  | cons op rest ih =>
    obtain ⟨first, one, last⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨second, two, eq⟩ := Option.bind_eq_some_iff.mp last
    cases eq
    obtain ⟨u,a⟩ := Edit.exact one
    obtain ⟨t,b⟩ := ih two
    exact ⟨u.trans t, fun x => bind_ok (a x) (b x)⟩

private theorem set_logged (r : Ref) (i : Nat) (v : Val) : Recorded (set r (.index i) v) :=
  Replay.require_logged (Replay.set_logged no_hooks_logged 1 r _ _ _)

private theorem get_logged (r : Ref) (i : Nat) : Recorded (get r (.index i)) :=
  Replay.get_logged no_hooks_logged 1 r _ _

theorem Edit.logged (op : Edit) (r : Ref) (v : Val) : Recorded (op.exec r v) := by
  cases op with
  | fill i => exact set_logged _ _ _
  | copy i j => exact (get_logged r i).bind (set_logged r j)
  | swap low high =>
    apply (get_logged r low).bind
    intro a
    apply (get_logged r high).bind
    intro b
    exact (set_logged r low b).bind fun _ => set_logged r high a

theorem perform_logged (r : Ref) (v : Val) (ops : List Edit) : Recorded (perform r v ops) := by
  induction ops with
  | nil => exact Replay.returned _
  | cons op rest ih => exact (op.logged r v).bind fun _ => ih


-- The direction is observable when the source and destination overlap.
-- Only a rightward overlap reverses the copy order.
def moves (part : RangeOps.Interval) : List Edit :=
  let indices := List.range part.count
  let order := if part.source < part.target && part.target < part.source + part.count then
    indices.reverse else indices
  order.map fun i => .copy (part.source+i) (part.target+i)

def fillRange (lo hi : Nat) : List Edit :=
  (List.range (hi - lo)).map fun i => .fill (lo+i)

def swaps (n : Nat) : List Edit :=
  (List.range (n / 2)).map fun i => .swap i (n-1-i)

local instance : Repr Index where
  reprPrec x prec := reprPrec x.offset prec

inductive Mutation where
  | reverse
  | copyWithin (target start : Index) (stop : Option Index)
  | fill (value : Term) (start : Index) (stop : Option Index)
  deriving DecidableEq, Repr

-- Non-fill instructions ignore the payload.
def Mutation.argument : Mutation → Term
  | .fill value _ _ => value
  | _ => .arith (.lit 0)

def Mutation.plan (n : Nat) : Mutation → List Edit
  | .reverse => swaps n
  | .copyWithin dst first last => moves (RangeOps.range n dst first last)
  | .fill _ first last => fillRange (first.position n) (RangeOps.stopAt n last)

def Mutation.runtime (n : Nat) : Mutation → List Edit
  | .reverse => swaps n
  | .copyWithin dst first last =>
    moves (RangeOps.interval n dst.number first.number (last.map Index.number))
  | .fill _ first last =>
    fillRange (Splice.startIndex n first.number) (RangeOps.endIndex n (last.map Index.number))

theorem Mutation.clipped (m : Mutation) (n : Nat) : m.runtime n = m.plan n := by
  cases m with
  | reverse => rfl
  | copyWithin =>
    simp only [runtime, plan, RangeOps.interval, RangeOps.range, Index.clipped,
      RangeOps.stop_clipped]
  | fill => simp only [runtime, plan, Index.clipped, RangeOps.stop_clipped]

def Mutation.reduce (s : Store) (env : Symbols) (r : Ref) (n : Nat) (m : Mutation) :
    Option Delta := do
  let value ← m.argument.reduce s env
  if (s r).proto = some 1 ∧ (s r).size = some n ∧
      (s r).fields.map Prod.fst = (List.range n).map Key.index ∧
      (s r).fields.lookup Dense.lengthKey = none then
    edits s r value (m.plan n)
  else none

def Mutation.exec (x : Int) (vars : Vars Val) (r : Ref) (n : Nat) (m : Mutation) : Action Val := do
  let value ← m.argument.eval x vars
  confirmLength r n
  perform r value (m.runtime n)
  ret (.ref r)

theorem Mutation.exact {m : Mutation} {env : Symbols} {n : Nat}
    (ok : m.reduce s env r n = some d) :
    Layout s d.store ∧ ∀ x, m.exec x (concrete x env) r n (heap s x) = some (d.out x (.ref r)) := by
  obtain ⟨value, arg, more⟩ := Option.bind_eq_some_iff.mp ok
  split at more
  · rename_i checks
    obtain ⟨layout, ran⟩ := edits_exact more
    refine ⟨layout, fun x => ?_⟩
    rw [exec, m.clipped]
    apply bind_ok (ys := d.events x) (Term.at_input arg x)
    apply bind_ok (ys := d.events x) (length_at checks.2.1 checks.2.2.2 x)
    have done := bind_ok (next := fun _ => ret (Val.ref r)) (r := .ok (.ref r))
      (ys := []) (u := heap d.store x) (ran x) rfl
    simp only [List.append_nil] at done
    exact done
  · contradiction


def read (s : Store) (r : Ref) (i : Nat) :=
  (s r).fields.lookup (Key.index i)

private theorem replace_row {xs : Fields Linear} {k : Key} {a : Point Linear}
    (p : Point Linear) (hit : xs.lookup k = some a) :
    replace k p xs = writeRow (k,p) xs := by
  induction xs with
  | nil => contradiction
  | cons head rest ih =>
    obtain ⟨j,q⟩ := head
    by_cases same : k = j
    · subst j; simp [replace, writeRow]
    · simp [List.lookup, same, Bool.beq_eq_decide_eq] at hit
      simp [replace, writeRow, same, ih hit]

theorem read_write {i : Nat} (ok : write s r (Key.index i) v = some d) (j : Nat) :
    read d.store r j = if j = i then some v else read s r j := by
  obtain ⟨old, hit, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  simp only [read, change, ite_true, replace_row _ hit]
  split
  · subst j; exact writeRow_read _ _ _
  · rename_i ne
    exact writeRow_other _ _ (fun h => ne (Key.index_injective h))

-- An output slot is either the fill argument (none) or a specific
-- original slot. This also tracks identity of object references.
def Edit.origin (i : Nat) : Edit → Option Nat
  | .swap lo hi => some (if i = hi then lo else if i = lo then hi else i)
  | .copy src dst => some (if i = dst then src else i)
  | .fill pos => if i = pos then none else some i

def traceBack (i : Nat) : List Edit → Option Nat
  | [] => some i
  | first :: rest => (traceBack i rest).bind (fun j => first.origin j)

def select (s : Store) (r : Ref) (v : Point Linear) : Option Nat → Option (Point Linear)
  | none => some v
  | some j => read s r j

theorem Edit.at_index {op : Edit} (ok : op.reduce s r v = some d) (i : Nat) :
    read d.store r i = select s r v (op.origin i) := by
  cases op with
  | fill j =>
    rw [read_write ok, origin]
    split <;> rfl
  | copy fromPos toPos =>
    obtain ⟨a, got, sent⟩ := Option.bind_eq_some_iff.mp ok
    rw [read_write sent, origin]
    split
    · exact got.symm
    · rfl
  | swap lo hi =>
    obtain ⟨a, low, t⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, high, m⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨one, left, n⟩ := Option.bind_eq_some_iff.mp m
    obtain ⟨two, right, eq⟩ := Option.bind_eq_some_iff.mp n
    cases eq
    change read two.store r i = _
    rw [read_write right, read_write left, origin]
    split
    · exact low.symm
    · split
      · exact high.symm
      · rfl

theorem trace_exact (ok : edits s r v ops = some d) (i : Nat) :
    read d.store r i = select s r v (traceBack i ops) := by
  induction ops generalizing s d with
  | nil => cases ok; rfl
  | cons first rest ih =>
    obtain ⟨one, head, t⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨two, tail, eq⟩ := Option.bind_eq_some_iff.mp t
    cases eq
    change read two.store r i = _
    rw [ih tail, traceBack]
    cases traceBack i rest with
    | none => rfl
    | some j => exact Edit.at_index head j


theorem trace_append (i : Nat) (a b : List Edit) :
    traceBack i (a ++ b) = (traceBack i b).bind fun j => traceBack j a := by
  induction a with
  | nil => rw [List.nil_append]; cases traceBack i b <;> rfl
  | cons head rest ih =>
    rw [List.cons_append, traceBack, ih]
    cases traceBack i b <;> rfl

theorem trace_snoc (i : Nat) (a : List Edit) (e : Edit) :
    traceBack i (a ++ [e]) = (e.origin i).bind fun j => traceBack j a := by
  rw [trace_append]
  rfl

private theorem forwards (src dst n i : Nat) (safe : dst ≤ src ∨ src + n ≤ dst) :
    traceBack i ((List.range n).map fun j => .copy (src+j) (dst+j)) =
      some (if dst ≤ i ∧ i < dst+n then src+(i-dst) else i) := by
  induction n generalizing i with
  | zero => simp [traceBack]; omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, trace_snoc, Edit.origin]
    simp only [Option.bind_some]
    rw [ih _ (by omega)]
    congr 1
    split <;> split <;> split <;> omega

private theorem backwards (src dst n i : Nat) (safe : src < dst) :
    traceBack i ((List.range n).reverse.map fun j => .copy (src+j) (dst+j)) =
      some (if dst ≤ i ∧ i < dst+n then src+(i-dst) else i) := by
  induction n with
  | zero => simp [traceBack]; omega
  | succ n ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, List.map_cons, traceBack, ih]
    simp only [Option.bind_some, Edit.origin]
    congr 1
    split <;> split <;> split <;> omega

theorem origin_moves (part : RangeOps.Interval) (i : Nat) :
    traceBack i (moves part) = some (RangeOps.origin part i) := by
  unfold moves
  dsimp only
  split
  · rename_i overlap
    simp only [Bool.and_eq_true, decide_eq_true_eq] at overlap
    exact backwards _ _ _ _ overlap.1
  · rename_i safe
    simp only [Bool.and_eq_true, decide_eq_true_eq] at safe
    exact forwards _ _ _ _ (by omega)

private theorem fill_count (lo count i : Nat) :
    traceBack i ((List.range count).map fun j => .fill (lo+j)) =
      if lo ≤ i ∧ i < lo+count then none else some i := by
  induction count with
  | zero => simp [traceBack]
  | succ count ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, trace_snoc, Edit.origin]
    split
    · rw [ite_eq_left (by omega)]; rfl
    · simp only [Option.bind_some, ih]
      split <;> split <;> first | rfl | omega

theorem origin_fill (lo hi i : Nat) :
    traceBack i (fillRange lo hi) = if lo ≤ i ∧ i < hi then none else some i := by
  rw [fillRange, fill_count]
  split <;> split <;> first | rfl | omega


private theorem swap_count (n count i : Nat) (room : 2 * count ≤ n) (inside : i < n) :
    traceBack i ((List.range count).map fun j => .swap j (n-1-j)) =
      some (if i < count ∨ n-count ≤ i then n-1-i else i) := by
  induction count generalizing i with
  | zero => simp [traceBack]; omega
  | succ count ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, trace_snoc, Edit.origin]
    simp only [Option.bind_some]
    rw [ih _ (by omega) (by split <;> first | omega | split <;> omega)]
    congr 1
    split <;> split <;> split <;> first | omega | split <;> omega

theorem origin_swaps {n i : Nat} (inside : i < n) :
    traceBack i (swaps n) = some (n-1-i) := by
  rw [swaps, swap_count _ _ _ (by omega) inside]
  congr 1
  split <;> omega

def Mutation.origin (n i : Nat) : Mutation → Option Nat
  | .reverse => some (n-1-i)
  | .copyWithin dst first last => some (RangeOps.origin (RangeOps.range n dst first last) i)
  | .fill _ first last =>
    if first.position n ≤ i ∧ i < RangeOps.stopAt n last then none else some i

theorem Mutation.origin_exact (m : Mutation) {n i : Nat} (inside : i < n) :
    traceBack i (m.plan n) = m.origin n i := by
  cases m with
  | reverse => exact origin_swaps inside
  | copyWithin => exact origin_moves _ _
  | fill => exact origin_fill _ _ _

theorem Mutation.at_index {m : Mutation} {env : Symbols} {n i : Nat}
    (ok : m.reduce s env r n = some d) (inside : i < n) :
    read d.store r i = match m.origin n i with
      | some j => read s r j
      | none => m.argument.reduce s env := by
  obtain ⟨value, arg, more⟩ := Option.bind_eq_some_iff.mp ok
  split at more
  · rw [trace_exact more, m.origin_exact inside, arg]
    cases m.origin n i <;> rfl
  · contradiction


def written (r : Ref) : Event → Option Key
  | .define dst k _ => if dst = r then some k else none
  | _ => none

def Edit.targets : Edit → List Nat
  | .swap lo hi => [lo, hi]
  | .copy _ dst => [dst]
  | .fill dst => [dst]

theorem Edit.writes {op : Edit} (ok : op.reduce s r v = some d) (x : Int) :
    (d.events x).map (written r) = op.targets.map (fun i => some (Key.index i)) := by
  cases op with
  | fill i =>
    obtain ⟨old, _, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp [written, targets]
  | copy i j =>
    obtain ⟨a, _, sent⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨old, _, eq⟩ := Option.bind_eq_some_iff.mp sent
    cases eq
    simp [written, targets]
  | swap lo hi =>
    obtain ⟨a, _, t⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, _, m⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨one, left, n⟩ := Option.bind_eq_some_iff.mp m
    obtain ⟨two, right, eq⟩ := Option.bind_eq_some_iff.mp n
    cases eq
    obtain ⟨_, _, l⟩ := Option.bind_eq_some_iff.mp left
    cases l
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp right
    cases h
    simp [Delta.thenDo, written, targets]

theorem writes (ok : edits s r v ops = some d) (x : Int) :
    (d.events x).map (written r) = (ops.flatMap Edit.targets).map (fun i => some (Key.index i)) := by
  induction ops generalizing s d with
  | nil => cases ok; rfl
  | cons op rest ih =>
    obtain ⟨first, head, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨last, tail, eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    simp only [Delta.thenDo, List.map_append, Edit.writes head, ih tail, List.flatMap_cons]

-- Even a self-copy produces the prescribed Set operations.
theorem Mutation.writes {m : Mutation} {env : Symbols} {n : Nat}
    (ok : m.reduce s env r n = some d) (x : Int) :
    (d.events x).map (written r) =
      ((m.plan n).flatMap Edit.targets).map (fun i => some (Key.index i)) := by
  obtain ⟨value, _, more⟩ := Option.bind_eq_some_iff.mp ok
  split at more
  · exact ArrayOps.writes more x
  · contradiction

end ArrayOps

end ECMA.Objects.Graph
