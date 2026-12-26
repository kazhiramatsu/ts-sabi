import ObjectDefine
import ObjectIndex

/- ECMA-262 (2025), 10.1.10, 13.5.1 and 28.1.4. Only ordinary
   objects, with property keys already converted to strings or symbols.
   The syntax reader uses module (strict) code exclusively. -/
namespace ECMA.Objects.Delete

private theorem filter_comm (p q : Key → Bool) (keys : List Key) :
    (keys.filter p).filter q = (keys.filter q).filter p := by
  simp only [List.filter_filter, Bool.and_comm]

private theorem eraseDups_filter (p : Key → Bool) (keys : List Key) :
    (keys.filter p).eraseDups = keys.eraseDups.filter p := by
  cases keys with
  | nil => rfl
  | cons a keys =>
    by_cases h : p a = true
    · rw [List.filter_cons_of_pos h, List.eraseDups_cons, List.eraseDups_cons,
        List.filter_cons_of_pos h, ← eraseDups_filter p _, filter_comm]
    · rw [List.filter_cons_of_neg h, List.eraseDups_cons, List.filter_cons_of_neg h,
        ← eraseDups_filter p _]
      have drop : (fun x => p x && !(x == a)) = p := by
        funext x
        by_cases eq : x = a <;> simp [eq, h]
      rw [List.filter_filter, drop]
termination_by keys.length
decreasing_by
  all_goals
    simp only [List.length_cons]
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private def indexed (k : Key) := k.arrayIndex.map (fun i => (i, k))
private def compareIndex (a b : Nat × Key) : Bool := a.1 ≤ b.1

private theorem pair_canonical (ys : List Key) (a : Nat × Key)
    (mem : a ∈ ys.filterMap indexed) : a.2 = Key.index a.1 := by
  obtain ⟨k, _, found⟩ := List.mem_filterMap.mp mem
  obtain ⟨i, idx, eq⟩ := Option.map_eq_some_iff.mp found
  subst a
  exact (Key.arrayIndex_iff.mp idx).2

private theorem sorted (entries : List (Nat × Key)) :
    (entries.mergeSort compareIndex).Pairwise (fun x y => x.1 ≤ y.1) := by
  have trans : ∀ a b c, compareIndex a b → compareIndex b c → compareIndex a c := by
    simp only [compareIndex, decide_eq_true_eq]
    exact fun _ _ _ h l => Nat.le_trans h l
  have total : ∀ a b, compareIndex a b || compareIndex b a := by
    simp only [compareIndex, Bool.or_eq_true, decide_eq_true_eq]
    exact fun a b => Nat.le_total _ _
  simpa [compareIndex] using List.pairwise_mergeSort trans total entries

-- Every numeric index has a unique canonical spelling. Hence sorting
-- and then removing a key yields precisely the same list as removing
-- the key first, even though the sorting comparison uses only numbers.
private theorem sorted_filter (p : Key → Bool) (keys : List Key) :
    (((keys.filter p).filterMap indexed).mergeSort compareIndex) =
      ((keys.filterMap indexed).mergeSort compareIndex).filter (p ∘ Prod.snd) := by
  have filtered : (keys.filter p).filterMap indexed =
      (keys.filterMap indexed).filter (p ∘ Prod.snd) := by
    rw [List.filterMap_filter, List.filter_filterMap]
    congr 1
    funext k
    cases h : k.arrayIndex <;> cases hp : p k <;> simp [indexed, h, hp, Option.filter]
  have perm := (List.mergeSort_perm ((keys.filter p).filterMap indexed) compareIndex)
  have perm' := (List.mergeSort_perm (keys.filterMap indexed) compareIndex).filter (p ∘ Prod.snd)
  refine List.Perm.eq_of_pairwise ?_ (sorted _) ((sorted _).filter _) ?_
  · intro a b ha hb ab ba
    have left := pair_canonical _ a (perm.mem_iff.mp ha)
    have right := pair_canonical _ b (List.mem_filter.mp (perm'.mem_iff.mp hb)).1
    have eq := Nat.le_antisymm ab ba
    exact Prod.ext eq (by rw [left, right, eq])
  · rw [filtered] at perm ⊢
    exact perm.trans perm'.symm

theorem order_filter (p : Key → Bool) (keys : List Key) :
    orderKeys (keys.filter p) = (orderKeys keys).filter p := by
  unfold orderKeys
  simp only [List.filter_append, List.filter_map]
  rw [filter_comm p, filter_comm p]
  exact congrArg (fun xs => xs.map Prod.snd ++ _ ++ _) (sorted_filter p keys)

private theorem removed (xs : List (Key × Descriptor)) (k : Key) :
    (xs.filter (fun p => p.1 != k)).lookup k = none := by
  simp
  grind

private theorem retained (xs : List (Key × Descriptor)) {k j : Key} (ne : j ≠ k) :
    (xs.filter (fun p => p.1 != k)).lookup j = xs.lookup j := by
  induction xs with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨a, d⟩ := pair
    by_cases h : k = a
    · subst a
      have other : (j == k) = false := by simp [ne]
      simp [List.lookup, other, ih]
    · simp [Ne.symm h, List.lookup, ih]

def remove (s : Heap) (x : Ref) (k : Key) := put s x ((s x).remove k)

structure Frame (s : Heap) (x : Ref) (k : Key) (t : Heap) : Prop where
  missing : (t x).own k = none
  rest : ∀ j, j ≠ k → (t x).own j = (s x).own j
  proto : (t x).proto = (s x).proto
  extensible : (t x).extensible = (s x).extensible
  privates : (t x).privates = (s x).privates
  others : ∀ y, y ≠ x → t y = s y
  order : (t x).ownKeys = (s x).ownKeys.filter (· != k)

theorem frame (s : Heap) (x : Ref) (k : Key) : Frame s x k (remove s x k) := by
  refine ⟨by simp [remove, Obj.own, Obj.remove, removed], ?_,
    by simp [remove, Obj.remove], by simp [remove, Obj.remove],
    by simp [remove, Obj.remove], ?_, ?_⟩
  · intro j ne
    simp [remove, Obj.own, Obj.remove, retained _ ne]
  · intro y ne
    simp [remove, ne]
  · simp only [remove, put_here, Obj.remove, Obj.ownKeys, ← order_filter, ← eraseDups_filter,
      List.filter_map]
    rfl

-- For object property references, sloppy delete and Reflect agree.
-- A strict delete expression instead raises TypeError on a false status.
inductive Method where
  | strict | sloppy | reflect
  deriving DecidableEq

def Method.denied : Method → Except Abrupt Val
  | .strict => .error (.error .typeError)
  | .sloppy | .reflect => .ok (.bool false)

def Method.invoke (m : Method) (x : Ref) (k : Key) : Action Val := do
  let ok ← ordinaryDelete x k
  if !ok && m == .strict then typeError else ret (.bool ok)

variable {s t : Heap} {x y : Ref} {k : Key} {d : Descriptor} {m : Method}

theorem absent (mode : Method) (missing : (s x).own k = none) :
    mode.invoke x k s = some ⟨s, .ok (.bool true), []⟩ := by
  have ok : ordinaryDelete x k s = some ⟨s, .ok true, []⟩ := by
    simp [ordinaryDelete, missing]
    rfl
  exact bind_ok (ys := []) ok rfl

theorem blocked (mode : Method) (found : (s x).own k = some d)
    (fixed : d.configurable = false) :
    mode.invoke x k s = some ⟨s, mode.denied, []⟩ := by
  have bad : ordinaryDelete x k s = some ⟨s, .ok false, []⟩ := by
    simp [ordinaryDelete, found, fixed]
    rfl
  unfold Method.invoke
  apply bind_ok (ys := []) bad
  cases mode <;> rfl

theorem deleted (mode : Method) (found : (s x).own k = some d)
    (allowed : d.configurable = true) :
    mode.invoke x k s = some ⟨remove s x k, .ok (.bool true), [.delete x k]⟩ := by
  have ok : ordinaryDelete x k s =
      some ⟨remove s x k, .ok true, [.delete x k]⟩ := by
    simp [ordinaryDelete, found, allowed]
    rfl
  exact bind_ok (ys := []) ok rfl

inductive Result (mode : Method) (s : Heap) (x : Ref) (k : Key) : Finish Val → Prop
  | absent (missing : (s x).own k = none) :
      Result mode s x k ⟨s, .ok (.bool true), []⟩
  | blocked {d : Descriptor} (found : (s x).own k = some d) (fixed : d.configurable = false) :
      Result mode s x k ⟨s, mode.denied, []⟩
  | deleted {d : Descriptor} (found : (s x).own k = some d) (allowed : d.configurable = true)
      (kept : Frame s x k (remove s x k)) :
      Result mode s x k ⟨remove s x k, .ok (.bool true), [.delete x k]⟩

theorem Result.run {out : Finish Val} (result : Result m s x k out) :
    m.invoke x k s = some out := by
  cases result with
  | absent miss => exact Delete.absent _ miss
  | blocked found no => exact Delete.blocked _ found no
  | deleted found yes _ => exact Delete.deleted _ found yes

theorem total (mode : Method) (s : Heap) (x : Ref) (k : Key) :
    ∃ out, Result mode s x k out := by
  cases found : (s x).own k with
  | none => exact ⟨_, .absent found⟩
  | some d =>
    cases yes : d.configurable with
    | false => exact ⟨_, .blocked found yes⟩
    | true => exact ⟨_, .deleted found yes (frame ..)⟩

theorem result_iff {out : Finish Val} :
    m.invoke x k s = some out ↔ Result m s x k out := by
  constructor
  · intro ran
    obtain ⟨_, actual⟩ := total m s x k
    obtain rfl := Option.some.inj (ran.symm.trans actual.run)
    exact actual
  · exact Result.run

theorem Result.again {out : Finish Val} (result : Result m s x k out) :
    m.invoke x k out.heap = some ⟨out.heap, out.result, []⟩ := by
  cases result with
  | absent miss => exact Delete.absent _ miss
  | blocked found no => exact Delete.blocked _ found no
  | deleted _ _ kept => exact Delete.absent _ kept.missing

theorem sloppy_eq (s : Heap) (x : Ref) (k : Key) :
    Method.sloppy.invoke x k s = Method.reflect.invoke x k s := by
  obtain ⟨_, result⟩ := total .reflect s x k
  cases result with
  | absent miss => rw [absent _ miss, absent _ miss]
  | blocked found no => rw [blocked _ found no, blocked _ found no]; rfl
  | deleted found yes _ => rw [deleted _ found yes, deleted _ found yes]

def enforce (out : Finish Val) : Finish Val :=
  match out.result with
  | .ok (.prim (.bool false)) => { out with result := .error (.error .typeError) }
  | _ => out

theorem strict_eq (s : Heap) (x : Ref) (k : Key) :
    Method.strict.invoke x k s = (Method.reflect.invoke x k s).map enforce := by
  obtain ⟨_, result⟩ := total .reflect s x k
  cases result with
  | absent miss => rw [absent _ miss, absent _ miss]; rfl
  | blocked found no => rw [blocked _ found no, blocked _ found no]; rfl
  | deleted found yes _ => rw [deleted _ found yes, deleted _ found yes]; rfl

-- A lookup on a prototype path disjoint from the edited object keeps
-- its original resolution. No bound on possible chain lengths is fixed.
inductive Away (s : Heap) (x : Ref) : Ref → Nat → Prop
  | here {y : Ref} (distinct : y ≠ x) : Away s x y 1
  | step {y z n : Nat} (distinct : y ≠ x) (parent : (s y).proto = some z)
      (rest : Away s x z n) : Away s x y (n+1)

variable {n : Nat} {desc : Option Descriptor}

theorem Frame.stable (kept : Frame s x k t) (path : Away s x y n)
    (before : Resolves s k y n desc) : Resolves t k y n desc := by
  induction before with
  | own found =>
    cases path with
    | here ne | step ne => exact .own (by rw [kept.others _ ne, found])
  | missing miss last =>
    cases path with
    | here ne | step ne =>
      exact .missing (by rw [kept.others _ ne, miss])
        (by rw [kept.others _ ne, last])
  | parent miss parent restBefore ih =>
    cases path with
    | here =>
      cases restBefore
    | step ne next rest =>
      obtain rfl := Option.some.inj (next.symm.trans parent)
      exact .parent (by rw [kept.others _ ne, miss]) (by rw [kept.others _ ne, parent]) (ih rest)

theorem Frame.reveals (kept : Frame s x k t) (parent : (s x).proto = some y)
    (path : Away s x y n) (before : Resolves s k y n desc) :
    Resolves t k x (n+1) desc :=
  .parent kept.missing (kept.proto.trans parent) (kept.stable path before)

theorem Frame.no_parent (kept : Frame s x k t) (last : (s x).proto = none) :
    Resolves t k x 1 none :=
  .missing kept.missing (kept.proto.trans last)

-- Delete does not make an object extensible. In particular, a
-- configurable property can disappear without being recreatable.
theorem Frame.redefine (kept : Frame s x k t) (p : Define.Patch) :
    Define.Accepts (t x) k p ↔ p.mixed = false ∧ (s x).extensible = true := by
  rw [Define.absent_iff kept.missing, kept.extensible]

theorem Frame.recreated (kept : Frame s x k t) (mode : Define.Method) (p : Define.Patch)
    (valid : p.mixed = false) (yes : (s x).extensible = true) :
    let d := p.complete none
    mode.invoke x k p t = some ⟨Define.install t x k d, .ok (mode.accepted x),
      [.define x k (Define.payload d)]⟩ ∧
    (Define.install t x k d x).ownKeys =
      orderKeys (((t x).props.map Prod.fst ++ [k]).eraseDups) := by
  have ok := (kept.redefine p).mpr ⟨valid, yes⟩
  constructor
  · simpa only [kept.missing] using Define.succeeded mode ok
  · simpa [kept.missing] using (Define.frame t x k (p.complete none)).order

theorem Frame.irreversible (kept : Frame s x k t) (mode : Define.Method) (p : Define.Patch)
    (valid : p.mixed = false) (no : (s x).extensible = false) :
    mode.invoke x k p t = some ⟨t, mode.denied, []⟩ :=
  Define.denied mode valid (by simp [Define.Allowed, kept.missing, kept.extensible, no])

end ECMA.Objects.Delete
