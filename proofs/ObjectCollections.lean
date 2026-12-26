import ForIn

/- ECMA-262 (2025), 7.3.23 EnumerableOwnProperties and 7.3.25
   CopyDataProperties, plus Reflect.ownKeys and ForIn.Order. Results
   observe the contents of fresh arrays, or the fresh object's own
   descriptors in creation order. No result identity escapes mid-copy.
   Hooks can mutate the source or throw while values are being read. -/
namespace ECMA.Objects.Collections
open ECMA.Objects.ForIn Prototypes

inductive Op where
  | keys | values | entries | reflect | inherited | spread
  deriving DecidableEq

abbrev Row := Key × Val

inductive Output where
  | names (keys : List Key)
  | values (values : List Val)
  | entries (rows : List Row)
  | copy (props : List (Key × Descriptor))

private def create (r : Row) : Key × Descriptor := (r.1, ⟨.data r.2 true, true, true⟩)

def Op.finish (op : Op) (rows : List Row) : Output :=
  match op with
  | .keys | .reflect | .inherited => .names (rows.map Prod.fst)
  | .values => .values (rows.map Prod.snd)
  | .entries => .entries rows
  | .spread => .copy (rows.map create)

def Op.reads : Op → Bool
  | .values | .entries | .spread => true
  | _ => false

def Op.inspected (op : Op) (o : Obj) :=
  if op = .spread then o.ownKeys else ForIn.names o

-- For spread, excluded keys are skipped before obtaining a descriptor.
-- Object.values and Object.entries never inspect symbols.
def inspect (read : Bool) (h : Hooks) (x : Ref) (k : Key) : Action (Option Row) := fun s =>
  if visible (s x) k then
    if read then do
      let out ← ordinaryGet h 1 x k (.ref x) s
      return ⟨out.heap, out.result.map (fun v => some (k, v)), out.events⟩
    else some ⟨s, .ok (some (k, .undef)), []⟩
  else some ⟨s, .ok none, []⟩

def walk (read : Bool) (h : Hooks) (x : Ref) : List Key → Action (List Row)
  | [] => ret []
  | k :: ks => fun s => do
    let one ← inspect read h x k s
    match one.result with
    | .error e => return ⟨one.heap, .error e, .inspect x k :: one.events⟩
    | .ok row =>
      let tail ← walk read h x ks one.heap
      return ⟨tail.heap, tail.result.map (row.toList ++ ·),
        .inspect x k :: (one.events ++ tail.events)⟩

private def fromSnapshot (op : Op) (h : Hooks) (x : Ref) (keys : List Key) :
    Action Output := fun s => do
  let out ← walk op.reads h x keys s
  return ⟨out.heap, out.result.map op.finish, .keys x (s x).ownKeys :: out.events⟩

def Op.run (op : Op) (h : Hooks) (fuel : Nat) (x : Ref) : Action Output := fun s =>
  match op with
  | .reflect => some ⟨s, .ok (.names (s x).ownKeys), [.keys x (s x).ownKeys]⟩
  | .inherited => do
    let names ← enumerate s fuel (some x) []
    return ⟨s, .ok (.names names), names.map (.inspect x)⟩
  | _ => fromSnapshot op h x (op.inspected (s x)) s

def copyExcept (h : Hooks) (x : Ref) (excluded : List Key) : Action Output := fun s =>
  fromSnapshot .spread h x ((s x).ownKeys.filter (fun k => !excluded.contains k)) s

theorem copy_all (s : Heap) (h : Hooks) (x : Ref) (fuel : Nat) :
    copyExcept h x [] s = Op.spread.run h fuel x s := by
  simp [copyExcept, Op.run, Op.inspected]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)]

-- A value read can invoke an arbitrary hook, unlike key inspection.
-- The closed, total fragment only requires data descriptors at the
-- visited, enumerable keys that are actually read.
def Stable (o : Obj) (read : Bool) (ks : List Key) :=
  ∀ k ∈ ks, visible o k = true → read = true →
    ∃ d v w, o.own k = some d ∧ d.kind = .data v w

def valueAt (o : Obj) (k : Key) : Val :=
  match o.own k with
  | some ⟨.data v _, _, _⟩ => v
  | _ => .undef

def row (o : Obj) (read : Bool) (k : Key) : Row :=
  (k, if read then valueAt o k else .undef)

variable {s : Heap} {x : Ref} {k : Key} {ks : List Key} {op : Op} {read : Bool}

theorem walk_stable (h : Hooks) (stable : Stable (s x) read ks) :
    walk read h x ks s =
      some ⟨s, .ok ((ks.filter (visible (s x))).map (row (s x) read)), ks.map (.inspect x)⟩ := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have tail := ih (fun j mem => stable j (List.mem_cons_of_mem _ mem))
    cases shown : visible (s x) k with
    | false => simp [walk, inspect, shown, tail, Except.map]
    | true =>
      have hit : inspect read h x k s = some ⟨s, .ok (some (row (s x) read k)), []⟩ := by
        cases read with
        | false => simp [inspect, shown, row]
        | true =>
          obtain ⟨d, v, w, found, data⟩ := stable k (by simp) shown rfl
          obtain ⟨kind, e, c⟩ := d
          change kind = _ at data
          subst kind
          simp [inspect, shown, ordinaryGet, found, row, valueAt, ret, Except.map]
      simp [walk, hit, shown, tail, Except.map]

-- Each listed key contributes exactly one output element. Spread also
-- copies enumerable symbols, including those with read-only attributes.
def spreadKeys (o : Obj) := o.ownKeys.filter (visible o)

def Op.selected (op : Op) (o : Obj) (chain : List Key) : List Key :=
  match op with
  | .reflect => o.ownKeys
  | .inherited => chain
  | .spread => spreadKeys o
  | _ => listed o

def Op.expected (op : Op) (o : Obj) (chain : List Key) :=
  op.finish ((op.selected o chain).map (row o op.reads))

def Op.events (op : Op) (o : Obj) (x : Ref) (chain : List Key) : List Event :=
  match op with
  | .reflect => [.keys x o.ownKeys]
  | .inherited => chain.map (.inspect x)
  | _ => .keys x o.ownKeys :: (op.inspected o).map (.inspect x)

structure Admitted (op : Op) (s : Heap) (x : Ref) (n : Nat) : Prop where
  data : Stable (s x) op.reads (op.inspected (s x))
  path : op = .inherited → Depth s (some x) n

def Ordered (op : Op) (s : Heap) (x : Ref) (n : Nat) (chain : List Key) :=
  op = .inherited → Order s (some x) n chain

variable {chain : List Key} {n fuel : Nat}

theorem Admitted.ordered (ok : Admitted op s x n) : ∃ keys, Ordered op s x n keys := by
  by_cases inherited : op = .inherited
  · obtain ⟨keys, order⟩ := ForIn.ordered (ok.path inherited)
    exact ⟨keys, fun _ => order⟩
  · exact ⟨[], fun bad => (inherited bad).elim⟩

theorem Ordered.correct (order : Ordered op s x n chain) (admitted : Admitted op s x n)
    (h : Hooks) (enough : n ≤ fuel) :
    op.run h fuel x s =
      some ⟨s, .ok (op.expected (s x) chain), op.events (s x) x chain⟩ := by
  have stable := walk_stable h admitted.data
  cases op with
  | reflect =>
    simp [Op.run, Op.expected, Op.finish, Op.selected, Op.events, List.map_map, Function.comp_def, row]
  | inherited =>
    simp [Op.run, (order rfl).collected enough, Op.expected, Op.finish, Op.selected, Op.events,
      List.map_map, Function.comp_def, row]
  | keys | values | entries | spread =>
    simp only [Op.run, fromSnapshot, stable]
    rfl

theorem walk_abort {t : Heap} {e : Abrupt} {xs : List Event} {h : Hooks}
    (fail : inspect read h x k s = some ⟨t, .error e, xs⟩) (later : List Key) :
    walk read h x (k :: later) s = some ⟨t, .error e, .inspect x k :: xs⟩ := by
  simp [walk, fail]

theorem walk_next {t u : Heap} {a : Option Row} {xs ys : List Event}
    {result : Except Abrupt (List Row)} {h : Hooks}
    (head : inspect read h x k s = some ⟨t, .ok a, xs⟩)
    (tail : walk read h x ks t = some ⟨u, result, ys⟩) :
    walk read h x (k :: ks) s =
      some ⟨u, result.map (a.toList ++ ·), .inspect x k :: (xs ++ ys)⟩ := by
  simp [walk, head, tail]

theorem spread_nodup (o : Obj) : (spreadKeys o).Nodup :=
  o.nodup_keys.sublist List.filter_sublist

theorem spread_iff (o : Obj) (k : Key) :
    k ∈ spreadKeys o ↔ ∃ d, o.own k = some d ∧ d.enumerable = true := by
  rw [spreadKeys, List.mem_filter, Obj.has_key, visible, Option.any_eq_true]
  exact ⟨And.right, fun ⟨d, hit, shown⟩ =>
    ⟨Option.isSome_iff_exists.mpr ⟨d, hit⟩, d, hit, shown⟩⟩

theorem spread_strings (o : Obj) : (spreadKeys o).filter text = listed o := by
  simp only [spreadKeys, listed, ForIn.names, List.filter_filter, Bool.and_comm]

theorem inherited_prefix (order : Order s (some x) n chain) :
    ∃ rest, chain = listed (s x) ++ rest ∧ ∀ k ∈ rest, (s x).own k = none := by
  cases order
  refine ⟨_, rfl, fun j mem => ?_⟩
  exact Option.isNone_iff_eq_none.mp (List.mem_filter.mp mem).2

def Output.width : Output → Nat
  | .names keys => keys.length
  | .values vs => vs.length
  | .entries pairs => pairs.length
  | .copy props => props.length

theorem width (op : Op) (o : Obj) (chain : List Key) :
    (op.expected o chain).width = (op.selected o chain).length := by
  cases op <;> simp [Op.expected, Op.finish, Output.width]

-- On a fresh object, the descriptor list has distinct keys. In
-- particular Reflect.ownKeys(copy).length counts precisely these fields.
private theorem dedup (xs : List Key) (ok : xs.Nodup) : xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    have h := List.nodup_cons.mp ok
    rw [List.eraseDups_cons, List.filter_eq_self.mpr, ih h.2]
    intro b mem
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    exact fun eq => h.1 (eq ▸ mem)

def copyProps (o : Obj) := ((spreadKeys o).map (row o true)).map create

theorem copy_result (o : Obj) (chain : List Key) :
    Op.spread.expected o chain = .copy (copyProps o) := rfl

theorem copy_keys (o : Obj) :
    (copyProps o).map Prod.fst = spreadKeys o := by
  simp [copyProps, List.map_map, Function.comp_def, create, row]

theorem copy_width (o : Obj) (proto : Option Ref) :
    ({ props := copyProps o, proto } : Obj).ownKeys.length =
      (Output.copy (copyProps o)).width := by
  rw [Obj.ownKeys, (orderKeys_perm _).length_eq]
  simp only [Output.width, copy_keys, dedup _ (spread_nodup _)]
  simp [copyProps]

theorem copied_data (o : Obj) (k : Key) (d : Descriptor) :
    (k, d) ∈ copyProps o ↔ k ∈ spreadKeys o ∧ d = ⟨.data (valueAt o k) true, true, true⟩ := by
  simp [copyProps, create, row, eq_comm]
  grind

structure Counts where
  own : Nat
  all : Nat
  result : Nat
  deriving DecidableEq, Repr

def Counts.Valid (op : Op) (c : Counts) : Prop :=
  c.own ≤ c.all ∧ match op with
    | .keys | .values | .entries => c.result = c.own
    | .reflect => c.result = c.all
    | .inherited => c.own ≤ c.result
    | .spread => c.own ≤ c.result ∧ c.result ≤ c.all

instance (op : Op) (c : Counts) : Decidable (Counts.Valid op c) := by
  unfold Counts.Valid
  cases op <;> exact inferInstanceAs (Decidable (_ ∧ _))

def counts (o : Obj) (out : Output) : Counts :=
  ⟨(listed o).length, o.ownKeys.length, out.width⟩

theorem Ordered.valid (order : Ordered op s x n chain) :
    Counts.Valid op (counts (s x) (op.expected (s x) chain)) := by
  have a : (listed (s x)).length ≤ (spreadKeys (s x)).length :=
    (spread_strings (s x)) ▸ List.length_filter_le _ _
  have b : (spreadKeys (s x)).length ≤ (s x).ownKeys.length := List.length_filter_le _ _
  simp only [counts, Counts.Valid, width]
  refine ⟨Nat.le_trans a b, ?_⟩
  cases op with
  | inherited =>
    obtain ⟨tail, eq, _⟩ := inherited_prefix (order rfl)
    simp [Op.selected, eq]
  | spread => exact ⟨a, b⟩
  | _ => rfl

end ECMA.Objects.Collections
