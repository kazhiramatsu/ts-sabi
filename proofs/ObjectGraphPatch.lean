import ObjectGraphJoin
import ObjectDefine

/- ECMA-262 (2025), §§23.1.3.31 and 35. Standard dense arrays with
   ordinary writable data properties. toSpliced may change the result
   length. For splice the existing receiver retains its fixed layout,
   so the number inserted must equal the number actually removed.
   Both explicit length writes still occur, even when size is unchanged. -/
namespace ECMA.Objects.Graph
open Script (Linear number constant)
open Collections (Row)
open Replay (Recorded)
open ECMA.Arrays.Sparse
open ECMA.Arrays.Sparse.RangeOps (Index)

namespace ArrayOps

local instance patchIndexRepr : Repr Index where
  reprPrec x prec := reprPrec x.offset prec

inductive Cut where
  | omitted
  | fromIndex (start : Index)
  | replace (start count : Index)
  deriving DecidableEq, Repr

-- Splice.plan computes the bounds independently of the inserted values.
-- Those values retain their full bigint/reference types in the graph.
def Cut.arguments : Cut → Splice.Arguments
  | .omitted => .omitted
  | .fromIndex start => .fromIndex start.number
  | .replace start count => .replace start.number count.number []

def Cut.bounds (n : Nat) : Cut → Nat × Nat
  | .omitted => (0,0)
  | .fromIndex start => (start.position n, n - start.position n)
  | .replace start count => (start.position n, min count.offset.toNat (n - start.position n))

def Cut.runtime (n : Nat) (cut : Cut) : Nat × Nat :=
  let p := Splice.plan n cut.arguments
  (p.start, p.remove)

theorem Cut.clipped (cut : Cut) (n : Nat) : cut.runtime n = cut.bounds n := by
  cases cut <;> simp only [runtime, arguments, bounds, Splice.plan, Splice.count,
    Index.clipped, Index.exact]

theorem Cut.fits (cut : Cut) (n : Nat) : (cut.bounds n).1 + (cut.bounds n).2 ≤ n := by
  rw [← cut.clipped]
  exact Splice.plan_fits n cut.arguments

def lengthValue (n : Nat) : Val := .prim (.num (.fromBig n))

def setLength (r : Ref) (n : Nat) : Action Unit :=
  set r Dense.lengthKey (lengthValue n)

def lengthWrite (s : Store) (r : Ref) (n : Nat) : Option Delta :=
  if (s r).size = some n ∧ (s r).fields.lookup Dense.lengthKey = none then
    some ⟨s, fun _ => [.define r Dense.lengthKey (lengthValue n)]⟩
  else none

variable {s : Store} {r src dst : Ref} {n : Nat} {d : Delta}

theorem length_exact (ok : lengthWrite s r n = some d) :
    d.store = s ∧ (s r).size = some n ∧ ∀ x,
      setLength r n (heap s x) = some (d.out x ()) := by
  unfold lengthWrite at ok
  split at ok
  · rename_i h
    cases ok
    refine ⟨rfl, h.1, fun x => ?_⟩
    have own : (heap s x r).own Dense.lengthKey = some (lengthDesc n) := by
      simp [heap, Cell.obj, Obj.own, lookup, List.lookup_append, h.2, h.1, lengthSlot]
    have wrote := (Resolves.own own).writable (hooks := Locals.noHooks)
      (v := lengthValue n) (old := lengthValue n) (y := r) (newDesc := lengthDesc n)
      rfl (by rw [dataDescriptor, own]; rfl) 0
    have kept : put (heap s x) r ((heap s x r).define Dense.lengthKey (lengthDesc n)) =
        heap s x := Define.install_same own
    rw [kept] at wrote
    exact bind_ok (ys := []) wrote rfl
  · contradiction


def rebase (start : Nat) (xs : List (Key × α)) : List (Key × α) :=
  (xs.zipIdx start).map fun (entry, i) => (Key.index i, entry.2)

theorem materialize_rebase (start : Nat) (xs : Fields Linear) (x : Int) :
    materialize x (rebase start xs) = rebase start (materialize x xs) := by
  simp [rebase, materialize, List.zipIdx_map, List.map_map, Function.comp_def]

theorem rebase_at {start i : Nat} {xs : List (Key × α)} {k : Key} {v : α}
    (hit : xs[i]? = some (k,v)) : (rebase start xs)[i]? = some (Key.index (start+i), v) := by
  simp [rebase, List.getElem?_map, List.getElem?_zipIdx, hit]

def segment (s : Store) (src : Ref) (start stop : Nat) :=
  chosen s src (.value (constant 0)) (window start stop)

def fetch (src : Ref) (start stop : Nat) : Action (List Row) :=
  collect src (.big 0) (window start stop)

variable {lo count : Nat} {rows : Fields Linear}

theorem section_exact {stop : Nat} (ok : segment s src lo stop = some rows) (x : Int) :
    fetch src lo stop (heap s x) = some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  unfold segment at ok
  have h := collect_exact ok x
  simpa [Point.eval, number, constant, fetch] using h

theorem section_length {stop : Nat} (ok : segment s src lo stop = some rows) :
    rows.length = stop - lo := by
  unfold segment at ok
  rw [chosen_length ok]
  simp [window]

theorem section_at {stop i : Nat} {v : Point Linear}
    (ok : segment s src lo stop = some rows) (inside : lo+i < stop)
    (hit : read s src (lo+i) = some v) : rows[i]? = some (.index 0, v) :=
  chosen_at (s := s) (src := src) (v := .value (constant 0)) ok (window_at inside) hit

-- splice reads only removed positions into the result. toSpliced
-- instead reads the two retained intervals, skipping deleted positions.
def resultRows (s : Store) (src : Ref) (n lo count : Nat) (items : Fields Linear)
    (mutating : Bool) : Option (Fields Linear) := do
  if mutating then segment s src lo (lo + count) else
    let left ← segment s src 0 lo
    let right ← segment s src (lo + count) n
    return left ++ items ++ right

def resultValues (src : Ref) (n lo count : Nat) (items : List Row)
    (mutating : Bool) : Action (List Row) := do
  if mutating then fetch src lo (lo + count) else
    let left ← fetch src 0 lo
    let right ← fetch src (lo + count) n
    ret (left ++ items ++ right)

variable {items : Fields Linear} {mutating : Bool}

theorem result_exact (ok : resultRows s src n lo count items mutating = some rows) (x : Int) :
    resultValues src n lo count (materialize x items) mutating (heap s x) =
      some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  cases mutating with
  | true => exact section_exact (stop := lo+count) ok x
  | false =>
    obtain ⟨left, one, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨right, two, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [materialize, List.map_append]
    exact bind_ok (ys := []) (section_exact one x) (bind_ok (ys := []) (section_exact two x) rfl)

theorem result_length (ok : resultRows s src n lo count items mutating = some rows)
    (fits : lo+count ≤ n) :
    rows.length = if mutating then count else n-count+items.length := by
  cases mutating with
  | true =>
    have h := section_length (s := s) (src := src) (lo := lo) (stop := lo+count) ok
    simpa using h
  | false =>
    obtain ⟨left, one, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨right, two, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [List.length_append, section_length one, section_length two, Bool.false_eq_true,
      ↓reduceIte]
    omega

theorem result_logged (src : Ref) (n lo count : Nat) (values : List Row) (mutating : Bool) :
    Recorded (resultValues src n lo count values mutating) := by
  cases mutating with
  | true => exact collect_logged _ _ _
  | false =>
    apply (collect_logged src _ _).bind
    intro
    apply (collect_logged src _ _).bind
    exact fun _ => Replay.returned _

def aftermath (s : Store) (src dst : Ref) (n lo count : Nat) (items : Fields Linear)
    (mutating : Bool) : Option Delta := do
  if mutating then
    let removed ← lengthWrite s dst count
    let updated ← populate src removed.store (rebase lo items)
    let final ← lengthWrite updated.store src n
    return removed.thenDo (updated.thenDo final)
  else some (.keep s)

def commitChanges (src dst : Ref) (n lo count : Nat) (items : List Row)
    (mutating : Bool) : Action Unit := do
  if mutating then
    setLength dst count
    fill src (rebase lo items)
    setLength src n
  else ret ()

theorem aftermath_exact (ok : aftermath s src dst n lo count items mutating = some d) :
    Layout s d.store ∧ ∀ x, commitChanges src dst n lo count (materialize x items)
      mutating (heap s x) = some (d.out x ()) := by
  cases mutating with
  | false => cases ok; exact ⟨Layout.refl _, fun _ => rfl⟩
  | true =>
    obtain ⟨a, first, later⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, writes, last⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨c, final, eq⟩ := Option.bind_eq_some_iff.mp last
    cases eq
    obtain ⟨ha, _, start⟩ := length_exact first
    obtain ⟨layout, run⟩ := fill_exact writes
    obtain ⟨hc, _, finish⟩ := length_exact final
    rw [ha] at layout
    refine ⟨show Layout s c.store from hc.symm ▸ layout, fun x => ?_⟩
    rw [commitChanges, ← materialize_rebase]
    exact bind_ok (start x) (bind_ok (run x) (finish x))

theorem length_logged (r : Ref) (n : Nat) : Recorded (setLength r n) :=
  Replay.require_logged (Replay.set_logged Script.no_hooks_logged 1 r _ _ _)

theorem commit_logged (src dst : Ref) (n lo count : Nat) (rows : List Row) (mutating : Bool) :
    Recorded (commitChanges src dst n lo count rows mutating) := by
  cases mutating with
  | false => exact Replay.returned _
  | true =>
    apply (length_logged dst count).bind
    intro
    apply (fill_logged src _).bind
    exact fun _ => length_logged src n

theorem after_frame (ok : aftermath s src dst n lo count items mutating = some d)
    (away : r ≠ src ∨ mutating = false) : d.store r = s r := by
  cases mutating with
  | false => cases ok; rfl
  | true =>
    obtain ⟨a, first, later⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, writes, last⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨c, final, eq⟩ := Option.bind_eq_some_iff.mp last
    cases eq
    change c.store r = s r
    rw [(length_exact final).1, initialized_elsewhere writes (by simpa using away),
      (length_exact first).1]

theorem rebase_keys (start : Nat) (xs : List (Key × α)) :
    (rebase start xs).map Prod.fst = (List.range' start xs.length).map Key.index := by
  apply List.ext_getElem (by simp [rebase])
  intro i left right
  simp [rebase]

theorem rebase_unique (start : Nat) (xs : List (Key × α)) :
    ((rebase start xs).map Prod.fst).Nodup := by
  rw [rebase_keys, List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp (fun h eq => h (Key.index_injective eq)) (List.nodup_range' 1)

theorem after_inserted {i : Nat} {key : Key} {p : Point Linear}
    (ok : aftermath s src dst n lo count items true = some d)
    (hit : items[i]? = some (key,p)) : read d.store src (lo+i) = some p := by
  obtain ⟨a, _, later⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b, writes, last⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨c, final, eq⟩ := Option.bind_eq_some_iff.mp last
  cases eq
  change read c.store _ _ = _
  rw [(length_exact final).1]
  exact initialized_at writes (rebase_unique lo items) (List.mem_of_getElem? (rebase_at hit))

theorem after_outside {i : Nat} (ok : aftermath s src dst n lo count items true = some d)
    (outside : i < lo ∨ lo + items.length ≤ i) : read d.store src i = read s src i := by
  obtain ⟨a, first, later⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b, writes, last⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨c, final, eq⟩ := Option.bind_eq_some_iff.mp last
  cases eq
  change read c.store _ _ = _
  rw [(length_exact final).1, ← (length_exact first).1]
  apply initialized_untouched writes
  rw [rebase_keys]
  intro inside
  obtain ⟨j, h, eq⟩ := List.mem_map.mp inside
  obtain rfl := Key.index_injective eq
  obtain ⟨offset, bound, idx⟩ := List.mem_range'.mp h
  omega

theorem args_length {env : Symbols} {terms : List Term}
    (ok : args s env terms = some rows) : rows.length = terms.length := by
  induction terms generalizing rows with
  | nil => cases ok; rfl
  | cons term rest ih =>
    obtain ⟨a, _, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, later, eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    exact congrArg Nat.succ (ih later)

structure Patch where
  mutating : Bool
  cut : Cut
  parts : List Term
  deriving DecidableEq, Repr

def Patch.size (n : Nat) (op : Patch) : Nat :=
  if op.mutating then (op.cut.bounds n).2 else n - (op.cut.bounds n).2 + op.parts.length

def Patch.allowed (n : Nat) (op : Patch) : Bool :=
  (match op.cut with | .replace .. => true | _ => op.parts.isEmpty) &&
    (!op.mutating || op.parts.length == (op.cut.bounds n).2) && op.size n < 4294967296

def Patch.reduce (s : Store) (env : Symbols) (src dst : Ref) (n : Nat) (op : Patch) :
    Option Delta := do
  let items ← args s env op.parts
  let (start, remove) := op.cut.bounds n
  let raw ← resultRows s src n start remove items op.mutating
  if src ≠ dst ∧ (s src).size = some n ∧ (s src).fields.lookup Dense.lengthKey = none ∧
      (s src).proto = some 1 ∧ (s src).fields.map Prod.fst = (List.range n).map Key.index ∧
      op.allowed n ∧ s dst = (reserve raw.length).linear ∧
      (s dst).fields.map Prod.fst = (reindex raw).map Prod.fst then
    let init ← populate dst s (reindex raw)
    let changes ← aftermath init.store src dst n start remove items op.mutating
    return init.thenDo changes
  else none

def Patch.exec (x : Int) (vars : Vars Val) (src dst : Ref) (n : Nat) (op : Patch) :
    Action Val := do
  let values ← evaluateArgs x vars op.parts
  confirmLength src n
  let (start, remove) := op.cut.runtime n
  let rows ← resultValues src n start remove values op.mutating
  fill dst (reindex rows)
  commitChanges src dst n start remove values op.mutating
  ret (.ref dst)

variable {env : Symbols} {op : Patch}

theorem Patch.exact (ok : op.reduce s env src dst n = some d) :
    Layout s d.store ∧ ∀ x, op.exec x (concrete x env) src dst n (heap s x) =
      some (d.out x (.ref dst)) := by
  obtain ⟨values, got, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨raw, contents, rest⟩ := Option.bind_eq_some_iff.mp more
  split at rest
  · rename_i valid
    obtain ⟨init, wrote, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨changes, changed, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨layout, filled⟩ := fill_exact wrote
    obtain ⟨layout', final⟩ := aftermath_exact changed
    refine ⟨Layout.trans layout layout', fun x => ?_⟩
    rw [exec, op.cut.clipped]
    apply bind_ok (ys := init.events x ++ changes.events x) (args_exact got x)
    apply bind_ok (ys := init.events x ++ changes.events x) (length_at valid.2.1 valid.2.2.1 x)
    apply bind_ok (ys := init.events x ++ changes.events x) (result_exact contents x)
    rw [← materialize_reindex]
    apply bind_ok (ys := changes.events x) (filled x)
    have finish := bind_ok (next := fun _ => ret (Val.ref dst)) (r := .ok (.ref dst))
      (ys := []) (u := heap changes.store x) (final x) rfl
    simp only [List.append_nil] at finish
    exact finish
  · contradiction

-- Exact before/after statement, including nested object identity. Only
-- the changed interval of a mutating receiver can differ from its input.
theorem Patch.effects (ok : op.reduce s env src dst n = some d) :
    let start := (op.cut.bounds n).1
    let remove := (op.cut.bounds n).2
    src ≠ dst ∧ (∀ r, r ≠ dst → (r ≠ src ∨ op.mutating = false) → d.store r = s r) ∧
    (d.store src).size = some n ∧ (d.store dst).size = some (op.size n) ∧
    ∃ items rows, args s env op.parts = some items ∧
      resultRows s src n start remove items op.mutating = some rows ∧
      (d.store dst).fields = reindex rows ∧
      (op.mutating = true → items.length = remove ∧
        (∀ i k p, items[i]? = some (k,p) → read d.store src (start+i) = some p) ∧
        (∀ i, i < start ∨ start+remove ≤ i → read d.store src i = read s src i)) := by
  have layout := (Patch.exact ok).1
  obtain ⟨values, got, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨raw, contents, rest⟩ := Option.bind_eq_some_iff.mp more
  split at rest
  · rename_i valid
    obtain ⟨ne, size, _, _, _, allowed, reserved, shape⟩ := valid
    obtain ⟨init, wrote, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨changes, changed, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    have len := result_length contents (op.cut.fits n)
    rw [args_length got] at len
    refine ⟨ne, fun _ away h => (after_frame changed h).trans (initialized_elsewhere wrote away),
      (layout _).1.trans size, ?_, values, raw, got, contents, ?_, fun active => ?_⟩
    · rw [(layout _).1, reserved]
      simp [reserve, Cell.linear, Graph.array, len, Patch.size, Cut.bounds]
    · change (changes.store dst).fields = reindex raw
      rw [after_frame changed (.inl (Ne.symm ne))]
      exact initialized_fields wrote (rebase_unique 0 raw) shape
    · have count : values.length = (op.cut.bounds n).2 := by
        rw [args_length got]
        simp [Patch.allowed, active] at allowed
        exact allowed.1.2
      rw [active] at changed
      refine ⟨count, fun _ _ _ hit => after_inserted (d := changes) changed hit, ?_⟩
      intro i outside
      have clean : read init.store src i = read s src i := by
        unfold read
        rw [initialized_elsewhere wrote ne]
      rw [← count] at outside
      exact (after_outside changed outside).trans clean
  · contradiction

end ArrayOps

end ECMA.Objects.Graph
