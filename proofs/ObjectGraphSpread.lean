import ObjectGraphSlice
import ObjectGraphExpr
import ObjectCollections
import ObjectScriptReplay

/- Shallow object and array copies. A fresh destination is reserved
   before use and bound only after all its fields are initialized.
   Object notation uses CopyDataProperties and respects exclusions.
   Array notation iterates dense indices with the intrinsic iterator,
   which does not enumerate string keys or copy the length property. -/
namespace ECMA.Objects.Graph
open Script (Linear number no_hooks_logged)
open Replay (Recorded)
open Collections (Row)

def selected (all excluded : List Key) := all.filter (fun k => !excluded.contains k)

def propertiesOf (s : Store) (src : Ref) (ks : List Key) : Fields Linear :=
  ks.filterMap fun k => ((s src).fields.lookup k).map (fun v => (k, v))

def objectRows (s : Store) (src : Ref) (excluded : List Key) :=
  propertiesOf s src (selected (keys s src) excluded)

def objectEvents (s : Store) (src : Ref) (excluded : List Key) :=
  let ks := keys s src
  Event.keys src ks :: (selected ks excluded).map (Event.inspect src)

def collectObject (src : Ref) (excluded : List Key) : Action (List Row) := do
  let h ← current
  let ks := (h src).ownKeys
  emit (.keys src ks)
  Collections.walk true Locals.noHooks src (selected ks excluded)

-- The same descriptor-producing operation as the general object
-- collection semantics, with the fresh address still unobservable.
theorem collect_is_copy (h : Heap) (src : Ref) (excluded : List Key) :
    Collections.copyExcept Locals.noHooks src excluded h =
      (collectObject src excluded h).map (fun out =>
        ⟨out.heap, out.result.map Collections.Op.spread.finish, out.events⟩) := by
  let ks := (h src).ownKeys
  let read := Collections.walk true Locals.noHooks src (selected ks excluded) h
  change (do
    let out ← read
    return (Finish.mk out.heap (out.result.map Collections.Op.spread.finish)
      (.keys src ks :: out.events)) : Option (Finish Collections.Output)) = _
  rw [collectObject, current_bind]
  simp only [Bind.bind, bindAction, emit, Option.bind_some]
  change _ = (read.bind (fun out => some {out with events := [Event.keys src ks] ++ out.events})).map _
  cases read <;> rfl

variable {s : Store} {src dst : Ref} {k : Key} {p : Point Linear}

theorem visible_at (x : Int) (hit : (s src).fields.lookup k = some p) :
    Collections.inspect true Locals.noHooks src k (heap s x) =
      some ⟨heap s x, .ok (some (k, p.eval (number x))), []⟩ := by
  have shown : ForIn.visible (heap s x src) k = true := by rw [ForIn.visible, found x hit]; rfl
  have value := get_value x hit
  unfold get at value
  simp [Collections.inspect, shown, value, Except.map]

theorem hidden_at (x : Int) (absent : (s src).fields.lookup k = none) :
    Collections.inspect true Locals.noHooks src k (heap s x) =
      some ⟨heap s x, .ok none, []⟩ := by
  have unseen : ForIn.visible (heap s x src) k = false := by
    rcases hidden x absent with missing | ⟨d, haveIt, invisible⟩
    · simp [ForIn.visible, missing]
    · simp [ForIn.visible, haveIt, invisible]
  simp [Collections.inspect, unseen]

theorem walk_exact (s : Store) (src : Ref) (ks : List Key) (x : Int) :
    Collections.walk true Locals.noHooks src ks (heap s x) =
      some ⟨heap s x, .ok (materialize x (propertiesOf s src ks)), ks.map (Event.inspect src)⟩ := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases hit : (s src).fields.lookup k with
    | none =>
      have step := Collections.walk_next (hidden_at x hit) ih
      simp [propertiesOf, materialize, hit, Except.map] at step ⊢
      exact step
    | some v =>
      have step := Collections.walk_next (visible_at x hit) ih
      simp [propertiesOf, materialize, hit, Except.map] at step ⊢
      exact step

theorem object_exact (s : Store) (src : Ref) (excluded : List Key) (x : Int) :
    collectObject src excluded (heap s x) =
      some ⟨heap s x, .ok (materialize x (objectRows s src excluded)), objectEvents s src excluded⟩ := by
  rw [collectObject, current_bind]
  simp only [same_keys, objectEvents, objectRows]
  exact bind_ok (v := ()) (t := heap s x) (xs := [.keys src (keys s src)])
    (ys := (selected (keys s src) excluded).map (Event.inspect src)) rfl (walk_exact ..)

theorem copied_descriptors (s : Store) (src : Ref) (excluded : List Key) (x : Int) :
    Collections.copyExcept Locals.noHooks src excluded (heap s x) =
      some ⟨heap s x, .ok (.copy (properties (number x) (objectRows s src excluded))),
        objectEvents s src excluded⟩ := by
  rw [collect_is_copy, object_exact]
  simp [Collections.Op.finish, materialize, properties, List.map_map, Function.comp_def, Except.map]
  intro _ _ _
  rfl'

-- Looping over the intrinsic array iterator is observable through
-- indexed reads. Recheck length on every next(), including done.
-- The size witness comes from the declared dense-array shape.
def confirmLength (src : Ref) (n : Nat) : Action Unit := do
  let v ← get src Dense.lengthKey
  if v.same (.prim (.num (.fromBig n))) then ret () else unsupported

def collectElements (src : Ref) (n : Nat) : List Nat → Action (List Row)
  | [] => do
    confirmLength src n
    ret []
  | i :: rest => do
    confirmLength src n
    let v ← get src (.index i)
    let tail ← collectElements src n rest
    ret ((.index i, v) :: tail)

def arrayRows (s : Store) (src : Ref) (n : Nat) : Option (Fields Linear) := do
  if (s src).size = some n ∧ ((s src).fields.lookup Dense.lengthKey).isNone then
    elements s src (List.range n)
  else none

theorem length_at {n : Nat}
    (size : (s src).size = some n) (absent : (s src).fields.lookup Dense.lengthKey = none)
    (x : Int) : confirmLength src n (heap s x) = some ⟨heap s x, .ok (), []⟩ := by
  have present : (heap s x src).own Dense.lengthKey = some (lengthDesc n) := by
    simp [heap, Cell.obj, Obj.own, lookup, List.lookup_append, absent, size, lengthSlot]
  have got := Dense.get_data Locals.noHooks (w := true) (e := false) (c := false)
    (v := .prim (.num (.fromBig n))) present 0
  apply bind_ok (ys := []) got
  simp [Val.same_iff, ret]

theorem elements_exact {n : Nat} {rows : Fields Linear} {indices : List Nat}
    (size : (s src).size = some n) (absent : (s src).fields.lookup Dense.lengthKey = none)
    (ok : elements s src indices = some rows) (x : Int) :
    collectElements src n indices (heap s x) =
      some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  induction indices generalizing rows with
  | nil =>
    cases ok
    exact bind_ok (ys := []) (length_at size absent x) rfl
  | cons i indices ih =>
    obtain ⟨v, found, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, rest, eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    apply bind_ok (ys := []) (length_at size absent x)
    apply bind_ok (ys := []) (get_value x found)
    exact bind_ok (ys := []) (ih rest) rfl

theorem array_exact {n : Nat} {rows : Fields Linear}
    (ok : arrayRows s src n = some rows) (x : Int) :
    collectElements src n (List.range n) (heap s x) =
      some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  unfold arrayRows at ok
  split at ok
  · rename_i h
    exact elements_exact h.1 (Option.isNone_iff_eq_none.mp h.2) ok x
  · contradiction

theorem inspect_logged (src : Ref) (k : Key) :
    Recorded (Collections.inspect true Locals.noHooks src k) := by
  intro h out ran
  simp only [Collections.inspect, ↓reduceIte] at ran
  split at ran
  · obtain ⟨step, emitted, eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    exact Replay.get_logged no_hooks_logged _ _ _ _ _ _ emitted
  · cases ran
    rfl

theorem walk_logged (src : Ref) (ks : List Key) :
    Recorded (Collections.walk true Locals.noHooks src ks) := by
  induction ks with
  | nil => exact Replay.returned _
  | cons k ks ih =>
    intro h out ran
    rw [Collections.walk] at ran
    obtain ⟨step, emitted, rest⟩ := Option.bind_eq_some_iff.mp ran
    have before := inspect_logged src k h step emitted
    cases r : step.result with
    | error e =>
      rw [r] at rest
      cases rest
      exact before
    | ok value =>
      rw [r] at rest
      obtain ⟨tail, later, eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      exact Replay.split_iff.mpr ⟨step.heap, before, ih step.heap tail later⟩

theorem object_logged (src : Ref) (excluded : List Key) : Recorded (collectObject src excluded) := by
  apply Replay.inspect.bind
  intro h
  apply (Replay.marker (.keys src (h src).ownKeys) (fun _ => rfl)).bind
  exact fun _ => walk_logged _ _

theorem confirm_logged (src : Ref) (n : Nat) : Recorded (confirmLength src n) := by
  apply (Replay.get_logged no_hooks_logged 1 src Dense.lengthKey (.ref src)).bind
  intro v
  split
  · exact Replay.returned _
  · exact Replay.missing

theorem elements_logged (src : Ref) (n : Nat) (indices : List Nat) :
    Recorded (collectElements src n indices) := by
  induction indices with
  | nil => exact (confirm_logged src n).bind fun _ => Replay.returned _
  | cons i rest ih =>
    apply (confirm_logged src n).bind
    intro
    apply (Replay.get_logged no_hooks_logged 1 src (.index i) (.ref src)).bind
    intro
    apply ih.bind
    exact fun _ => Replay.returned _

-- Fill slots on the still-private destination. All slots are reserved
-- writable, enumerable and configurable. State and identity are
-- preserved on the source, including when a row is a reference.
def populate (dst : Ref) (s : Store) : Fields Linear → Option Delta
  | [] => some (Delta.keep s)
  | (k, v) :: more => do
    let first ← write s dst k v
    let tail ← populate dst first.store more
    return first.thenDo tail

def fill (dst : Ref) : List Row → Action Unit
  | [] => ret ()
  | (k, v) :: rest => do
    set dst k v
    fill dst rest

theorem fill_logged (dst : Ref) (rows : List Row) : Recorded (fill dst rows) := by
  induction rows with
  | nil => exact Replay.returned _
  | cons item rest ih =>
    cases item
    apply (Replay.require_logged (Replay.set_logged no_hooks_logged _ _ _ _ _)).bind
    exact fun _ => ih

theorem fill_exact {rows : Fields Linear} {d : Delta}
    (ok : populate dst s rows = some d) :
    Layout s d.store ∧ ∀ x, fill dst (materialize x rows) (heap s x) = some (d.out x ()) := by
  induction rows generalizing s d with
  | nil => cases ok; exact ⟨Layout.refl _, fun _ => rfl⟩
  | cons pair tail ih =>
    obtain ⟨k, v⟩ := pair
    obtain ⟨head, wrote, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨later, rest, eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    obtain ⟨layout, proceed⟩ := ih rest
    exact ⟨Layout.trans (write_layout wrote) layout,
      fun x => bind_ok (set_value x wrote) (proceed x)⟩

private theorem lookup_changed {old : Point Linear} {xs : Fields Linear} (p : Point Linear)
    (hit : xs.lookup k = some old) : (replace k p xs).lookup k = some p := by
  induction xs with
  | nil => contradiction
  | cons head rest ih =>
    obtain ⟨j, v⟩ := head
    by_cases h : k = j
    · subst k; simp [replace]
    · simp [replace, List.lookup, h, Bool.beq_eq_decide_eq] at hit ⊢
      exact ih hit

private theorem lookup_kept {j : Key} {xs : Fields Linear} (p : Point Linear) (ne : j ≠ k) :
    (replace k p xs).lookup j = xs.lookup j := by
  induction xs with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨index, v⟩ := head
    by_cases h : k = index
    · subst index
      simp [replace, List.lookup, ne, Bool.beq_eq_decide_eq]
    · simp [replace, List.lookup, h, ih]

theorem initialized_elsewhere {rows : Fields Linear} {d : Delta} {r : Ref}
    (ok : populate dst s rows = some d) (ne : r ≠ dst) : d.store r = s r := by
  induction rows generalizing s d with
  | nil => cases ok; rfl
  | cons head rest ih =>
    obtain ⟨k, v⟩ := head
    obtain ⟨first, wrote, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, later, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨old, hit, step⟩ := Option.bind_eq_some_iff.mp wrote
    cases step
    exact (ih later).trans (by simp [change, ne])

theorem initialized_untouched {rows : Fields Linear} {d : Delta}
    (ok : populate dst s rows = some d) (ne : k ∉ rows.map Prod.fst) :
    (d.store dst).fields.lookup k = (s dst).fields.lookup k := by
  induction rows generalizing s d with
  | nil => cases ok; rfl
  | cons head rest ih =>
    obtain ⟨j, v⟩ := head
    obtain ⟨first, wrote, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, later, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨old, hit, step⟩ := Option.bind_eq_some_iff.mp wrote
    cases step
    simp only [List.map_cons, List.mem_cons, not_or] at ne
    exact (ih later ne.2).trans (by simp only [change, ite_true]; exact lookup_kept _ ne.1)

theorem initialized_at {rows : Fields Linear} {d : Delta}
    (ok : populate dst s rows = some d) (unique : (rows.map Prod.fst).Nodup)
    (part : (k, p) ∈ rows) : (d.store dst).fields.lookup k = some p := by
  induction rows generalizing s d with
  | nil => contradiction
  | cons head rest ih =>
    obtain ⟨j, v⟩ := head
    obtain ⟨first, wrote, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, later, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨old, hit, step⟩ := Option.bind_eq_some_iff.mp wrote
    cases step
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp part with eq | member
    · cases eq
      exact (initialized_untouched later unique.1).trans
        (by simp only [change, ite_true]; exact lookup_changed _ hit)
    · exact ih (d := tail) later unique.2 member

private theorem same_entries {a b : Fields Linear} (shape : a.map Prod.fst = b.map Prod.fst)
    (uniq : (b.map Prod.fst).Nodup) (hit : ∀ k p, (k, p) ∈ b → a.lookup k = some p) : a = b := by
  induction b generalizing a with
  | nil => simpa using shape
  | cons head tail ih =>
    obtain ⟨k, p⟩ := head
    cases a with
    | nil => simp at shape
    | cons first rest =>
      obtain ⟨j, v⟩ := first
      simp only [List.map_cons, List.cons.injEq] at shape
      obtain ⟨rfl, shape⟩ := shape
      have eq := hit j p (by simp)
      rw [List.lookup_cons_self] at eq
      cases eq
      simp only [List.map_cons, List.nodup_cons] at uniq
      congr 1
      apply ih shape uniq.2
      intro key val mem
      have ne : key ≠ j := by
        intro equal
        subst key
        exact uniq.1 (List.mem_map.mpr ⟨(j, val), mem, rfl⟩)
      have actual := hit key val (List.mem_cons_of_mem _ mem)
      simpa [List.lookup, ne, Bool.beq_eq_decide_eq] using actual

theorem initialized_fields {rows : Fields Linear} {d : Delta}
    (ok : populate dst s rows = some d) (unique : (rows.map Prod.fst).Nodup)
    (shape : (s dst).fields.map Prod.fst = rows.map Prod.fst) : (d.store dst).fields = rows :=
  same_entries (((fill_exact ok).1 dst).2.2.trans shape) unique
    (fun _ _ => initialized_at ok unique)

-- Array binding patterns consume their leading positions first.
-- Remaining dense elements keep their identity and receive new
-- indices starting at zero.
def collectSuffix (src : Ref) (n skip : Nat) : Action (List Row) := do
  let rest ← collectElements src n ((List.range n).drop skip)
  ret (reindex rest)

theorem suffix_exact {n skip : Nat} {rows : Fields Linear}
    (ok : suffixRows s src n skip = some rows) (x : Int) :
    collectSuffix src n skip (heap s x) =
      some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  unfold suffixRows at ok
  split at ok
  · rename_i h
    obtain ⟨values, done, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rw [materialize_reindex]
    exact bind_ok (ys := []) (elements_exact h.1 (Option.isNone_iff_eq_none.mp h.2) done x) rfl
  · contradiction

inductive Spread where
  | object (excluded : List Key)
  | array (size : Nat)
  | tail (size skip : Nat)
  deriving DecidableEq, Repr

def Spread.rows (s : Store) (src : Ref) : Spread → Option (Fields Linear)
  | .object excluded => some (objectRows s src excluded)
  | .array n => arrayRows s src n
  | .tail n skip => suffixRows s src n skip

def Spread.events (s : Store) (src : Ref) : Spread → List Event
  | .object excluded => objectEvents s src excluded
  | .array _ | .tail _ _ => []

def Spread.collect (src : Ref) : Spread → Action (List Row)
  | .object excluded => collectObject src excluded
  | .array n => collectElements src n (List.range n)
  | .tail n skip => collectSuffix src n skip

def Spread.reserve (rows : Fields Linear) : Spread → Cell Locals.Expr
  | .object _ => record (rows.map fun (key, _) => (key, .value (.lit 0)))
  | .array n => Graph.array (List.replicate n (.value (.lit 0)))
  | .tail n skip => Graph.array (List.replicate (n-skip) (.value (.lit 0)))

def Spread.reduce (s : Store) (dst src : Ref) (mode : Spread) : Option Delta := do
  let rows ← mode.rows s src
  let target := (mode.reserve rows).linear
  if dst ≠ src ∧ (rows.map Prod.fst).Nodup ∧ (s dst) = target ∧
      (s dst).fields.map Prod.fst = rows.map Prod.fst then
    let d ← populate dst s rows
    return ⟨d.store, fun x => mode.events s src ++ d.events x⟩
  else none

def Spread.exec (dst src : Ref) (mode : Spread) : Action Unit := do
  let rows ← mode.collect src
  fill dst rows

theorem Spread.collect_exact {mode : Spread} {rows : Fields Linear}
    (ok : mode.rows s src = some rows) (x : Int) :
    mode.collect src (heap s x) =
      some ⟨heap s x, .ok (materialize x rows), mode.events s src⟩ := by
  cases mode with
  | object excluded => cases ok; exact object_exact s src excluded x
  | array n => exact array_exact ok x
  | tail n skip => exact suffix_exact ok x

theorem Spread.logged (dst src : Ref) (mode : Spread) : Recorded (mode.exec dst src) := by
  apply Replay.Recorded.bind
  · cases mode with
    | object excluded => exact object_logged src excluded
    | array n => exact elements_logged src n _
    | tail n skip =>
      apply (elements_logged src n _).bind
      exact fun _ => Replay.returned _
  · exact fill_logged dst

theorem Spread.exact {mode : Spread} {d : Delta} (ok : mode.reduce s dst src = some d) :
    Layout s d.store ∧ ∀ x, mode.exec dst src (heap s x) = some (d.out x ()) := by
  obtain ⟨rows, collected, next⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at next
  split at next
  · obtain ⟨step, init, eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    obtain ⟨layout, ran⟩ := fill_exact init
    exact ⟨layout, fun x => bind_ok (Spread.collect_exact collected x) (ran x)⟩
  · contradiction

theorem Spread.shallow {mode : Spread} {d : Delta} (ok : mode.reduce s dst src = some d) :
    dst ≠ src ∧ mode.rows s src = some (d.store dst).fields ∧
      ∀ r, r ≠ dst → d.store r = s r := by
  obtain ⟨rows, collected, next⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at next
  split at next
  · rename_i checks
    obtain ⟨step, init, eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    have exactRows := initialized_fields init checks.2.1 checks.2.2.2
    exact ⟨checks.1, collected.trans (congrArg some exactRows.symm),
      fun _ ne => initialized_elsewhere (d := step) init ne⟩
  · contradiction

theorem property_copied {excluded : List Key} :
    (k,p) ∈ objectRows s src excluded ↔
      k ∉ excluded ∧ (s src).fields.lookup k = some p := by
  unfold objectRows propertiesOf selected
  constructor
  · intro mem
    obtain ⟨j, kept, pair⟩ := List.mem_filterMap.mp mem
    obtain ⟨v, found, eq⟩ := Option.map_eq_some_iff.mp pair
    cases eq
    exact ⟨by simpa using (List.mem_filter.mp kept).2, found⟩
  · rintro ⟨kept, h⟩
    have known : k ∈ keys s src := by
      rw [← same_keys s src 0, Obj.has_key, found 0 h]
      rfl
    exact List.mem_filterMap.mpr ⟨k, List.mem_filter.mpr ⟨known, by simp [kept]⟩, by simp [h]⟩

theorem Spread.captured {mode : Spread} {d : Delta} {rows : Fields Linear}
    (ok : mode.reduce s dst src = some d) (eq : mode.rows s src = some rows)
    (mem : (k,p) ∈ rows) : (d.store dst).fields.lookup k = some p := by
  obtain ⟨actual, collected, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj (eq.symm.trans collected)
  dsimp only at next
  split at next
  · rename_i checks
    obtain ⟨step, init, result⟩ := Option.bind_eq_some_iff.mp next
    cases result
    exact initialized_at (d := step) init checks.2.1 mem
  · contradiction

theorem Spread.object_slot {d : Delta} {excluded : List Key}
    (ok : Spread.reduce s dst src (.object excluded) = some d)
    (hit : (s src).fields.lookup k = some p) (kept : k ∉ excluded) :
    (d.store dst).fields.lookup k = some p :=
  Spread.captured ok rfl (property_copied.mpr ⟨kept, hit⟩)

theorem Spread.excluded {d : Delta} {excluded : List Key}
    (ok : Spread.reduce s dst src (.object excluded) = some d) (removed : k ∈ excluded) :
    (d.store dst).fields.lookup k = none := by
  have rows : some (objectRows s src excluded) = some (d.store dst).fields :=
    (Spread.shallow ok).2.1
  rw [← Option.some.inj rows]
  apply List.lookup_eq_none_iff.mpr
  rintro ⟨j, v⟩ found
  apply bne_iff_ne.mpr
  intro same
  change k = j at same
  exact (property_copied.mp found).1 (same ▸ removed)

theorem element_copied {rows : Fields Linear} {indices : List Nat} {i : Nat}
    (done : elements s src indices = some rows) (inRange : i ∈ indices)
    (hit : (s src).fields.lookup (.index i) = some p) : (.index i,p) ∈ rows := by
  induction indices generalizing rows with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨v, value, more⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨rest, tail, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rcases List.mem_cons.mp inRange with rfl | member
    · obtain rfl := Option.some.inj (hit.symm.trans value)
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih tail member)

theorem Spread.array_slot {d : Delta} {i n : Nat}
    (ok : Spread.reduce s dst src (.array n) = some d) (inside : i < n)
    (hit : (s src).fields.lookup (.index i) = some p) :
    (d.store dst).fields.lookup (.index i) = some p := by
  have rows := (Spread.shallow ok).2.1
  apply Spread.captured ok rows
  simp only [Spread.rows, arrayRows] at rows
  split at rows
  · exact element_copied rows (List.mem_range.mpr inside) hit
  · contradiction

theorem Spread.tail_slot {d : Delta} {i n skip : Nat}
    (ok : Spread.reduce s dst src (.tail n skip) = some d) (inside : skip + i < n)
    (hit : (s src).fields.lookup (.index (skip + i)) = some p) :
    (d.store dst).fields.lookup (.index i) = some p := by
  have rows := (Spread.shallow ok).2.1
  exact Spread.captured ok rows (List.mem_of_getElem? (suffix_at rows inside hit))

theorem Spread.tail_size {d : Delta} {n skip : Nat}
    (ok : Spread.reduce s dst src (.tail n skip) = some d) :
    (d.store dst).size = some (n-skip) ∧
      (d.store dst).fields.map Prod.fst = (List.range (n-skip)).map Key.index := by
  refine ⟨?_, (suffix_size (s := s) (src := src) (n := n) (skip := skip) (Spread.shallow ok).2.1).2⟩
  rw [((Spread.exact ok).1 dst).1]
  obtain ⟨rows, _, next⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at next
  split at next
  · rename_i checks
    rw [checks.2.2.1]
    simp [Spread.reserve, Cell.linear, Graph.array]
  · contradiction

end ECMA.Objects.Graph
