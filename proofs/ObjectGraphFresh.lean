import ObjectGraphMerge

/- Object.assign({}, ...sources) starts with no own keys. Ordinary
   [[Set]] can create a property after walking through Object.prototype.
   Source objects are distinct from this new target. They may alias
   each other. No hooks, inherited setters or __proto__ are admitted. -/
namespace ECMA.Objects.Graph
open Script (Linear number)

namespace Fresh

def atTarget (s : Store) (dst : Ref) (rows : Fields Linear) : Store :=
  fun r => if r = dst then record rows else s r

abbrev methods := ordinary Locals.noHooks 2

def overlay (initial rows : Fields Linear) :=
  rows.foldl (fun acc p => writeRow p acc) initial

def entries (s : Store) : List Ref → Fields Linear
  | [] => []
  | src :: more => propertiesOf s src (keys s src) ++ entries s more

def keyEvents (s : Store) (dst src : Ref) (x : Int) : List Key → List Event
  | [] => []
  | k :: ks =>
    let inspected := Event.inspect src k
    let tail := keyEvents s dst src x ks
    match (s src).fields.lookup k with
    | none => inspected :: tail
    | some p => inspected :: .define dst k (p.eval (number x)) :: tail

def events (s : Store) (dst : Ref) (x : Int) : List Ref → List Event
  | [] => []
  | src :: rest => .keys src (keys s src) ::
      (keyEvents s dst src x (keys s src) ++ events s dst x rest)

variable {s : Store} {dst src : Ref} {k : Key} {p : Point Linear}

theorem overlay_append (init xs ys : Fields Linear) :
    overlay init (xs ++ ys) = overlay (overlay init xs) ys := by
  simp only [overlay, List.foldl_append]

theorem put_fields (x : Int) (rows : Fields Linear) :
    properties (number x) (writeRow (k,p) rows) =
      update k (Dense.data (p.eval (number x))) (properties (number x) rows) := by
  induction rows with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨j,q⟩ := head
    by_cases same : k = j
    · subst j; simp [writeRow, properties, update]
    · simp [properties] at ih
      simp [writeRow, properties, update, same, ih]

theorem put_target (s : Store) (dst : Ref) (x : Int) (rows : Fields Linear) :
    heap (atTarget s dst (writeRow (k,p) rows)) x =
      put (heap (atTarget s dst rows) x) dst
        ((heap (atTarget s dst rows) x dst).define k (Dense.data (p.eval (number x)))) := by
  funext r
  by_cases same : r = dst
  · subst r
    rw [put_here]
    simp [heap, atTarget, record, Cell.obj, Obj.define, lengthSlot, put_fields]
  · rw [put_other _ _ same]
    simp only [heap, atTarget, same, ↓reduceIte]

private theorem create {h : Heap} {v : Val}
    (absent : (h dst).own k = none) (proto : (h dst).proto = some 0)
    (ext : (h dst).extensible = true) (base : h 0 = {}) :
    ordinarySet Locals.noHooks 2 dst k v (.ref dst) h =
      some ⟨put h dst ((h dst).define k (Dense.data v)), .ok true, [.define dst k v]⟩ := by
  have path : Resolves h k dst 2 none :=
    .parent absent proto (.missing (by rw [base]; rfl) (by rw [base]))
  have sent := path.set (hooks := Locals.noHooks) (v := v) (self := .ref dst) 0
  rw [sent]
  have allowed : dataDescriptor (h dst) k v = some (Dense.data v) := by
    simp [dataDescriptor, absent, ext, Dense.data]
  simp [setDescriptor, writeData, allowed]
  rfl

theorem set_exact (base : s 0 = {}) (fresh : dst ≠ 0) (x : Int) (rows : Fields Linear) :
    requireSet (ordinarySet Locals.noHooks 2 dst k (p.eval (number x)) (.ref dst))
      (heap (atTarget s dst rows) x) =
    some ⟨heap (atTarget s dst (writeRow (k,p) rows)) x, .ok (),
      [.define dst k (p.eval (number x))]⟩ := by
  rw [put_target]
  have addr : atTarget s dst rows dst = record rows := by simp [atTarget]
  have empty : heap (atTarget s dst rows) x 0 = {} := by
    simp [heap, atTarget, Ne.symm fresh, base, Cell.obj, properties, lengthSlot]
  cases own : rows.lookup k with
  | none =>
    have absent : (heap (atTarget s dst rows) x dst).own k = none := by
      simp [heap, addr, Obj.own, record, Cell.obj, lengthSlot, lookup, own]
    exact bind_ok (ys := []) (create absent (by rw [heap, addr]; rfl) rfl empty) rfl
  | some q =>
    have hit : (atTarget s dst rows dst).fields.lookup k = some q := by
      rw [addr]; exact own
    have path := Resolves.own (found x hit)
    have sent := path.writable (hooks := Locals.noHooks) (v := p.eval (number x))
      (old := q.eval (number x)) (y := dst) (newDesc := Dense.data (p.eval (number x)))
      rfl (by rw [dataDescriptor, found x hit]; rfl) 1
    exact bind_ok (ys := []) sent rfl


theorem copy_exact (base : s 0 = {}) (fresh : dst ≠ 0) (different : src ≠ dst)
    (x : Int) (ks : List Key) (rows : Fields Linear) :
    copyKeys methods dst src ks (heap (atTarget s dst rows) x) =
      some ⟨heap (atTarget s dst (overlay rows (propertiesOf s src ks))) x, .ok (),
        keyEvents s dst src x ks⟩ := by
  induction ks generalizing rows with
  | nil => rfl
  | cons key rest ih =>
    have ok : atTarget s dst rows src = s src := by simp [atTarget, different]
    have same : (atTarget s dst rows src).fields.lookup key = (s src).fields.lookup key :=
      congrArg (fun cell => cell.fields.lookup key) ok
    cases h : (s src).fields.lookup key with
    | none =>
      simp only [propertiesOf, List.filterMap_cons, h, Option.map_none, keyEvents]
      exact bind_ok (ys := keyEvents s dst src x rest)
        (copy_ignored Locals.noHooks 2 dst (hidden x (same.trans h))) (ih rows)
    | some q =>
      have hit := found x (same.trans h)
      have got := Dense.get_data Locals.noHooks (w := true) (e := true) (c := true) hit 1
      have sent := set_exact (p := q) (k := key) base fresh x rows
      simp only [propertiesOf, List.filterMap_cons, h, Option.map_some, keyEvents]
      exact bind_ok (ys := keyEvents s dst src x rest)
        (copy_after_get hit rfl got sent) (ih (writeRow (key,q) rows))

theorem one_exact (base : s 0 = {}) (fresh : dst ≠ 0) (different : src ≠ dst)
    (x : Int) (rows : Fields Linear) :
    assignOne methods dst (.ref src) (heap (atTarget s dst rows) x) =
      some ⟨heap (atTarget s dst (overlay rows (propertiesOf s src (keys s src)))) x,
        .ok (), .keys src (keys s src) :: keyEvents s dst src x (keys s src)⟩ := by
  have same : (heap (atTarget s dst rows) x src).ownKeys = keys s src := by
    rw [← same_keys s src x]
    simp only [heap, atTarget, different, ↓reduceIte]
  rw [← same]
  apply assign_snapshot
  rw [same]
  exact copy_exact base fresh different x _ _

theorem execute (base : s 0 = {}) (fresh : dst ≠ 0) {sources : List Ref}
    (separate : dst ∉ sources) (x : Int) (rows : Fields Linear) :
    objectAssign methods dst (sources.map Val.ref) (heap (atTarget s dst rows) x) =
      some ⟨heap (atTarget s dst (overlay rows (entries s sources))) x,
        .ok (.ref dst), events s dst x sources⟩ := by
  induction sources generalizing rows with
  | nil => rfl
  | cons src rest ih =>
    simp only [List.mem_cons, not_or] at separate
    simp only [List.map_cons, entries, overlay_append, events]
    exact bind_ok (ys := events s dst x rest)
      (one_exact base fresh (Ne.symm separate.1) x rows) (ih separate.2 _)


theorem overlay_keys (initial xs : Fields Linear)
    (covered : ∀ k ∈ xs.map Prod.fst, k ∈ initial.map Prod.fst) :
    (overlay initial xs).map Prod.fst = initial.map Prod.fst := by
  induction xs generalizing initial with
  | nil => rfl
  | cons head tail ih =>
    have key := covered head.1 (by simp)
    have same := writeRow_keys head initial
    rw [ite_eq_left key] at same
    change (overlay (writeRow head initial) tail).map Prod.fst = _
    refine (ih _ ?_).trans same
    intro k member
    rw [same]
    exact covered k (by simp [member])

theorem overlay_lookup (a b xs : Fields Linear) (k : Key)
    (same : k ∉ xs.map Prod.fst → a.lookup k = b.lookup k) :
    (overlay a xs).lookup k = (overlay b xs).lookup k := by
  induction xs generalizing a b with
  | nil => exact same (by simp)
  | cons head tail ih =>
    obtain ⟨j, q⟩ := head
    change (overlay (writeRow (j,q) a) tail).lookup k = (overlay (writeRow (j,q) b) tail).lookup k
    apply ih
    intro absent
    by_cases hit : k = j
    · subst j; rw [writeRow_read, writeRow_read]
    · rw [writeRow_other _ _ hit, writeRow_other _ _ hit]
      exact same (by simp [hit, absent])

private theorem fields_ext (a b : Fields Linear)
    (same : a.map Prod.fst = b.map Prod.fst) (unique : (b.map Prod.fst).Nodup)
    (equal : ∀ k, a.lookup k = b.lookup k) : a = b := by
  induction b generalizing a with
  | nil => simpa using same
  | cons head tail ih =>
    obtain ⟨j, v⟩ := head
    cases a with
    | nil => simp at same
    | cons front rest =>
      obtain ⟨i, u⟩ := front
      simp only [List.map_cons, List.cons.injEq] at same
      obtain ⟨rfl, keys⟩ := same
      have key := equal i
      rw [List.lookup_cons_self, List.lookup_cons_self] at key
      cases key
      simp only [List.map_cons, List.nodup_cons] at unique
      congr 1
      apply ih _ keys unique.2
      intro k
      by_cases hit : k = i
      · subst k
        have absent : ∀ l : Fields Linear, i ∉ l.map Prod.fst → l.lookup i = none := by
          intro l outside
          exact List.lookup_eq_none_iff.mpr fun pair mem => bne_iff_ne.mpr fun same =>
            outside (List.mem_map.mpr ⟨pair, mem, same.symm⟩)
        exact (absent rest (by rw [keys]; exact unique.1)).trans (absent tail unique.1).symm
      · simpa [List.lookup, hit, Bool.beq_eq_decide_eq] using equal k

-- Preallocating exactly the final key sequence does not change the
-- result. Each provisional value is overwritten before publication.
theorem preallocate (initial xs : Fields Linear)
    (shape : initial.map Prod.fst = (combine xs).map Prod.fst)
    (unique : (initial.map Prod.fst).Nodup) : overlay initial xs = combine xs := by
  have key : ∀ k, k ∈ initial.map Prod.fst ↔ k ∈ xs.map Prod.fst := by
    intro k; rw [shape, combine_keys, List.mem_eraseDups]
  refine fields_ext _ _ ((overlay_keys initial xs (fun k h => (key k).mpr h)).trans shape)
    (shape ▸ unique) (fun k => ?_)
  apply overlay_lookup initial [] xs k
  intro absent
  exact List.lookup_eq_none_iff.mpr fun pair mem => bne_iff_ne.mpr fun eq =>
    absent ((key k).mp (List.mem_map.mpr ⟨pair, mem, eq.symm⟩))


def result (s : Store) (sources : List Ref) := combine (entries s sources)

def reduce (s : Store) (dst : Ref) (sources : List Ref) : Option Delta :=
  let rows := (s dst).fields
  let final := result s sources
  if s 0 = {} ∧ dst ≠ 0 ∧ dst ∉ sources ∧ s dst = record rows ∧
      rows.map Prod.fst = final.map Prod.fst ∧ (rows.map Prod.fst).Nodup then
    some ⟨atTarget s dst final, fun x => events s dst x sources⟩
  else none

theorem at_self (s : Store) (dst : Ref) (same : s dst = record (s dst).fields) :
    atTarget s dst (s dst).fields = s := by
  funext r
  by_cases eq : r = dst
  · subst r; simpa only [atTarget, ite_true] using same.symm
  · simp [atTarget, eq]

theorem allocated_empty (s : Store) (dst : Ref) (x : Int) :
    heap (atTarget s dst []) x = put (heap s x) dst {proto := some 0} := by
  funext r
  by_cases eq : r = dst
  · subst r
    rw [put_here]
    simp only [heap, atTarget, ite_true]
    rfl
  · rw [put_other _ _ eq]
    simp only [heap, atTarget, eq, ↓reduceIte]

-- Both executions return exactly the same target identity, heap and
-- event stream. In particular the second one starts from an empty
-- ordinary object, so all property creations run through [[Set]].
theorem exact {sources : List Ref} {d : Delta} (ok : reduce s dst sources = some d) :
    Layout s d.store ∧ ∀ x,
      objectAssign methods dst (sources.map Val.ref) (heap s x) = some (d.out x (.ref dst)) ∧
      objectAssign methods dst (sources.map Val.ref) (put (heap s x) dst {proto := some 0}) =
        some (d.out x (.ref dst)) := by
  unfold reduce at ok
  dsimp only at ok
  split at ok
  · rename_i checks
    obtain ⟨base, fresh, separate, own, shape, unique⟩ := checks
    cases ok
    refine ⟨fun r => ?_, fun x => ?_⟩
    · by_cases eq : r = dst
      · subst r
        have info := congrArg (fun c => (c.size, c.proto)) own
        simp only [record, Prod.mk.injEq] at info
        simp only [atTarget, ite_true, record]
        exact ⟨info.1.symm, info.2.symm, shape.symm⟩
      · simp [atTarget, eq]
    · have reserved := execute base fresh separate x (s dst).fields
      rw [at_self _ _ own, preallocate _ _ shape unique] at reserved
      have actual := execute base fresh separate x []
      rw [allocated_empty] at actual
      exact ⟨reserved, actual⟩
  · contradiction

theorem final_fields {sources : List Ref} {d : Delta} (ok : reduce s dst sources = some d) :
    (d.store dst).fields = result s sources ∧ ∀ r, r ≠ dst → d.store r = s r := by
  unfold reduce at ok
  dsimp only at ok
  split at ok
  · cases ok
    exact ⟨by simp [atTarget, record], fun r ne => by simp [atTarget, ne]⟩
  · contradiction

end Fresh

inductive Target where
  | existing (path : Path)
  | fresh (addr : Ref)
  deriving DecidableEq, Repr

def Target.base : Target → Path
  | .existing path => path
  | .fresh addr => .root addr

def Target.methods : Target → Methods
  | .existing _ => dispatch
  | .fresh _ => Fresh.methods

def Target.plan (s : Store) (dst : Ref) (refs : List Ref) : Target → Option Delta
  | .existing _ => assign dst s refs
  | .fresh _ => Fresh.reduce s dst refs

-- Verify that resolving source paths also works with a truly empty
-- target at allocation time. This checks the complete paths, including
-- every intermediate object used to reach the sources.
def Target.ready (s : Store) (env : Symbols) (args : List Path) (refs : List Ref) : Target → Bool
  | .existing _ => true
  | .fresh dst => args.mapM (Path.address (Fresh.atTarget s dst []) env) == some refs

theorem Target.exact {s : Store} {dst : Ref} {refs : List Ref} {target : Target} {d : Delta}
    (ok : target.plan s dst refs = some d) :
    Layout s d.store ∧ ∀ x,
      objectAssign target.methods dst (refs.map Val.ref) (heap s x) = some (d.out x (.ref dst)) := by
  cases target with
  | existing => exact assign_exact ok
  | fresh =>
    obtain ⟨layout, both⟩ := Fresh.exact ok
    exact ⟨layout, fun x => (both x).1⟩

structure Application where
  id : Nat
  target : Target
  args : List Path
  deriving DecidableEq, Repr

end ECMA.Objects.Graph
