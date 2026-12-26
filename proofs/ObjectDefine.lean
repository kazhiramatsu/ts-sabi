import ObjectLaws
import ObjectKeys

/- ECMA-262 (2025), 6.2.6.5, 10.1.6, 20.1.2.4 and 28.1.3.
   Targets are ordinary objects. A request comes from a plain descriptor
   literal with no inherited descriptor fields or user conversions.
   Getter and setter references are callable. No user code is invoked
   by the definition itself. Property access remains a separate action. -/
namespace ECMA.Objects.Define

-- For get and set, none means absent and some none means a present
-- field whose value is undefined. The distinction matters on updates.
structure Patch where
  value : Option Val := none
  writable : Option Bool := none
  getter : Option (Option Ref) := none
  setter : Option (Option Ref) := none
  enumerable : Option Bool := none
  configurable : Option Bool := none

def Patch.isData (p : Patch) := p.value.isSome || p.writable.isSome
def Patch.isAccessor (p : Patch) := p.getter.isSome || p.setter.isSome
def Patch.mixed (p : Patch) := p.isData && p.isAccessor

def emptyData : Descriptor := ⟨.data .undef false, false, false⟩

-- Retain omitted attributes within a kind. Changing kind retains the
-- common attributes but starts fresh with the new kind's defaults.
def Patch.fields (p : Patch) : Property → Property
  | .data v w =>
    if p.isAccessor then .accessor (p.getter.getD none) (p.setter.getD none)
    else .data (p.value.getD v) (p.writable.getD w)
  | .accessor g t =>
    if p.isData then .data (p.value.getD .undef) (p.writable.getD false)
    else .accessor (p.getter.getD g) (p.setter.getD t)

def Patch.complete (p : Patch) (current : Option Descriptor) : Descriptor :=
  let old := current.getD emptyData
  ⟨p.fields old.kind, p.enumerable.getD old.enumerable, p.configurable.getD old.configurable⟩

-- Legal replacements at a non-configurable key, expressed without
-- reference to the Boolean decision procedure below.
inductive Retains : Property → Property → Prop
  | locked (v : Val) : Retains (.data v false) (.data v false)
  | writable (v w : Val) (flag : Bool) : Retains (.data v true) (.data w flag)
  | methods (g t : Option Ref) : Retains (.accessor g t) (.accessor g t)

def Allowed (o : Obj) (k : Key) (next : Descriptor) : Prop :=
  match o.own k with
  | none => o.extensible = true
  | some old => old.configurable = true ∨
    next.configurable = false ∧ next.enumerable = old.enumerable ∧ Retains old.kind next.kind

def compatible : Property → Property → Bool
  | .data _ true, .data .. => true
  | .data old false, .data v writable => !writable && v.same old
  | .accessor g t, .accessor g' t' => g' == g && t' == t
  | _, _ => false

theorem compatible_iff (before after : Property) :
    compatible before after = true ↔ Retains before after := by
  constructor
  · cases before with
    | data v w =>
      cases after with
      | data new flag =>
        cases w with
        | true => exact fun _ => .writable ..
        | false =>
          simp only [compatible, Bool.and_eq_true, Bool.not_eq_true', Val.same_iff]
          rintro ⟨rfl, rfl⟩
          exact .locked _
      | accessor => cases w <;> intro bad <;> contradiction
    | accessor g t =>
      cases after with
      | data => intro bad; contradiction
      | accessor =>
        simp only [compatible, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨rfl, rfl⟩
        exact .methods ..
  · intro kept
    cases kept <;> simp [compatible, Val.same_iff]

def permits (o : Obj) (k : Key) (next : Descriptor) : Bool :=
  match o.own k with
  | none => o.extensible
  | some old => old.configurable ||
    (!next.configurable && next.enumerable == old.enumerable && compatible old.kind next.kind)

theorem permits_iff (o : Obj) (k : Key) (next : Descriptor) :
    permits o k next = true ↔ Allowed o k next := by
  cases h : o.own k <;> simp [permits, Allowed, h, compatible_iff, and_assoc]

def Accepts (o : Obj) (k : Key) (p : Patch) :=
  p.mixed = false ∧ Allowed o k (p.complete (o.own k))

inductive Method where
  | object | reflect
  deriving DecidableEq

def Method.accepted (m : Method) (x : Ref) : Val :=
  match m with
  | .object => .ref x
  | .reflect => .bool true

def Method.denied (m : Method) : Except Abrupt Val :=
  match m with
  | .object => .error (.error .typeError)
  | .reflect => .ok (.bool false)

def install (s : Heap) (x : Ref) (k : Key) (next : Descriptor) :=
  put s x ((s x).define k next)

-- The existing define event carries the new data value. An accessor
-- has no data payload, so its event uses undefined. Its identities
-- are observable directly in the post-state's descriptor.
def payload (d : Descriptor) : Val :=
  match d.kind with
  | .data v _ => v
  | .accessor .. => .undef

def define (x : Ref) (k : Key) (p : Patch) : Action Bool := do
  if p.mixed then typeError else
    let s ← current
    let next := p.complete ((s x).own k)
    if permits (s x) k next then
      commit x ((s x).define k next) (.define x k (payload next))
      ret true
    else ret false

def Method.invoke (m : Method) (x : Ref) (k : Key) (p : Patch) : Action Val := do
  let ok ← define x k p
  match m with
  | .reflect => ret (.bool ok)
  | .object => if ok then ret (.ref x) else typeError

variable {s : Heap} {x : Ref} {o : Obj} {k : Key} {p : Patch}
  {old next : Descriptor} {method : Method}

theorem define_invalid (bad : p.mixed = true) :
    define x k p s = some ⟨s, .error (.error .typeError), []⟩ := by
  simp [define, bad]
  rfl

theorem define_denied (valid : p.mixed = false)
    (denied : ¬ Allowed (s x) k (p.complete ((s x).own k))) :
    define x k p s = some ⟨s, .ok false, []⟩ := by
  simp [define, valid, permits_iff, denied]
  rfl

theorem define_success (ok : Accepts (s x) k p) :
    let d := p.complete ((s x).own k)
    define x k p s = some ⟨install s x k d, .ok true, [.define x k (payload d)]⟩ := by
  simp [define, ok.1, permits_iff, ok.2]
  rfl

theorem invalid (m : Method) (bad : p.mixed = true) :
    m.invoke x k p s = some ⟨s, .error (.error .typeError), []⟩ :=
  bind_error (define_invalid bad) _

theorem denied (m : Method) (valid : p.mixed = false)
    (blocked : ¬ Allowed (s x) k (p.complete ((s x).own k))) :
    m.invoke x k p s = some ⟨s, m.denied, []⟩ := by
  unfold Method.invoke
  apply bind_ok (ys := []) (define_denied valid blocked)
  cases m <;> rfl

theorem succeeded (m : Method) (ok : Accepts (s x) k p) :
    let d := p.complete ((s x).own k)
    m.invoke x k p s =
      some ⟨install s x k d, .ok (m.accepted x), [.define x k (payload d)]⟩ := by
  unfold Method.invoke
  apply bind_ok (ys := []) (define_success ok)
  cases m <;> rfl

private theorem update_keys (pairs : List (Key × Descriptor)) (k : Key) (d : Descriptor) :
    (update k d pairs).map Prod.fst =
      if (pairs.lookup k).isSome then pairs.map Prod.fst else pairs.map Prod.fst ++ [k] := by
  induction pairs with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨a, b⟩ := pair
    by_cases h : k = a
    · subst a; simp [update, List.lookup]
    · have other : (k == a) = false := by simp [h]
      simp only [update, h, ↓reduceIte, List.lookup, other, List.map_cons, ih, List.cons_append]
      split <;> simp_all

-- The only property that can change is k on x. Its creation position
-- is retained on redefinition, and a new key joins the creation list
-- before OrdinaryOwnPropertyKeys applies numeric and symbol ordering.
structure Frame (s : Heap) (x : Ref) (k : Key) (d : Descriptor) (t : Heap) : Prop where
  actual : (t x).own k = some d
  otherKeys : ∀ j, j ≠ k → (t x).own j = (s x).own j
  proto : (t x).proto = (s x).proto
  extensible : (t x).extensible = (s x).extensible
  privates : (t x).privates = (s x).privates
  others : ∀ y, y ≠ x → t y = s y
  order : (t x).ownKeys =
    if ((s x).own k).isSome then (s x).ownKeys
    else orderKeys ((((s x).props.map Prod.fst) ++ [k]).eraseDups)

theorem frame (s : Heap) (x : Ref) (k : Key) (d : Descriptor) :
    Frame s x k d (install s x k d) := by
  refine ⟨by simp [install], ?_, by simp [install, Obj.define],
    by simp [install, Obj.define], by simp [install, Obj.define], ?_, ?_⟩
  · intro j ne
    simp [install, Obj.own_other _ ne]
  · intro y ne
    simp [install, ne]
  · simp only [install, put_here, Obj.ownKeys, Obj.define, update_keys, Obj.own]
    split <;> simp_all

-- A relational specification of all three outcomes. A malformed
-- descriptor throws even with Reflect. An incompatible descriptor is
-- a normal false only with Reflect. Neither path updates the object.
inductive Result (m : Method) (s : Heap) (x : Ref) (k : Key) (p : Patch) : Finish Val → Prop
  | invalid (bad : p.mixed = true) : Result m s x k p ⟨s, .error (.error .typeError), []⟩
  | denied (valid : p.mixed = false) (blocked : ¬ Allowed (s x) k (p.complete ((s x).own k))) :
      Result m s x k p ⟨s, m.denied, []⟩
  | accepted (ok : Accepts (s x) k p)
      (kept : Frame s x k (p.complete ((s x).own k)) (install s x k (p.complete ((s x).own k)))) :
      Result m s x k p ⟨install s x k (p.complete ((s x).own k)), .ok (m.accepted x),
        [.define x k (payload (p.complete ((s x).own k)))]⟩

theorem Result.run {out : Finish Val} (meaning : Result method s x k p out) :
    method.invoke x k p s = some out := by
  cases meaning with
  | invalid h => exact Define.invalid _ h
  | denied valid blocked => exact Define.denied _ valid blocked
  | accepted ok _ => exact succeeded _ ok

theorem total (m : Method) (s : Heap) (x : Ref) (k : Key) (p : Patch) :
    ∃ out, Result m s x k p out := by
  cases valid : p.mixed with
  | true => exact ⟨_, .invalid valid⟩
  | false =>
    by_cases yes : Allowed (s x) k (p.complete ((s x).own k))
    · exact ⟨_, .accepted ⟨valid, yes⟩ (frame ..)⟩
    · exact ⟨_, .denied valid yes⟩

theorem result_iff {out : Finish Val} :
    method.invoke x k p s = some out ↔ Result method s x k p out := by
  constructor
  · intro ran
    obtain ⟨_, actual⟩ := total method s x k p
    obtain rfl := Option.some.inj (ran.symm.trans actual.run)
    exact actual
  · exact Result.run

theorem absent_iff (missing : o.own k = none) :
    Accepts o k p ↔ p.mixed = false ∧ o.extensible = true := by
  simp [Accepts, Allowed, missing]

theorem configurable_iff (found : o.own k = some old) (yes : old.configurable = true) :
    Accepts o k p ↔ p.mixed = false := by
  simp [Accepts, Allowed, found, yes]

theorem data_to_accessor (v : Val) (w e c : Bool) (accessor : p.isAccessor = true) :
    p.complete (some ⟨.data v w, e, c⟩) =
      ⟨.accessor (p.getter.getD none) (p.setter.getD none),
        p.enumerable.getD e, p.configurable.getD c⟩ := by
  simp [Patch.complete, Patch.fields, accessor]

theorem accessor_to_data (g t : Option Ref) (e c : Bool) (data : p.isData = true) :
    p.complete (some ⟨.accessor g t, e, c⟩) =
      ⟨.data (p.value.getD .undef) (p.writable.getD false),
        p.enumerable.getD e, p.configurable.getD c⟩ := by
  simp [Patch.complete, Patch.fields, data]

theorem readonly_value_iff {v : Val} {e : Bool} (w : Val)
    (found : o.own k = some ⟨.data v false, e, false⟩) :
    Accepts o k { value := some w } ↔ w.same v = true := by
  rw [Accepts, ← permits_iff]
  simp [permits, Patch.complete, Patch.fields, Patch.mixed, Patch.isData, Patch.isAccessor,
    found, compatible]

theorem locked_getter_iff {g t : Option Ref} {e : Bool} (new : Option Ref)
    (found : o.own k = some ⟨.accessor g t, e, false⟩) :
    Accepts o k { getter := some new } ↔ new = g := by
  rw [Accepts, ← permits_iff]
  simp [permits, Patch.complete, Patch.fields, Patch.mixed, Patch.isData, Patch.isAccessor,
    found, compatible]

-- SameValue success for a fixed property leaves the entire heap unchanged.
def Locked : Property → Prop
  | .data _ writable => writable = false
  | .accessor .. => True

theorem fixed (found : o.own k = some old) (no : old.configurable = false)
    (locked : Locked old.kind) (accepted : Allowed o k next) : next = old := by
  obtain ⟨a, b, c⟩ := old
  obtain ⟨i, j, l⟩ := next
  change c = false at no
  subst c
  simp only [Allowed, found, Bool.false_eq_true, false_or] at accepted
  obtain ⟨rfl, rfl, retained⟩ := accepted
  cases retained <;> first | rfl | contradiction

private theorem update_same (pairs : List (Key × Descriptor)) (found : pairs.lookup k = some old) :
    update k old pairs = pairs := by
  induction pairs with
  | nil => contradiction
  | cons pair tail ih =>
    obtain ⟨a, b⟩ := pair
    by_cases h : k = a
    · subst a
      simp [List.lookup] at found
      simp [update, found]
    · have other : (k == a) = false := by simp [h]
      simp only [List.lookup, other] at found
      simp [update, h, ih found]

theorem install_same (found : (s x).own k = some old) : install s x k old = s := by
  funext y
  by_cases same : y = x
  · subst y
    simp [install, Obj.define, update_same (s x).props found]
  · simp [install, same]

theorem fixed_success (m : Method) (found : (s x).own k = some old)
    (no : old.configurable = false) (locked : Locked old.kind) (ok : Accepts (s x) k p) :
    m.invoke x k p s = some ⟨s, .ok (m.accepted x), [.define x k (payload old)]⟩ := by
  simpa only [fixed found no locked ok.2, install_same found] using (succeeded m ok)

-- Reading through a child or directly with a distinct receiver still
-- passes the original receiver to the new accessor.
variable {t : Heap} {d : Descriptor} {y : Ref}

theorem Frame.own (kept : Frame s x k d t) : Resolves t k x 1 (some d) :=
  .own kept.actual

theorem Frame.inherited (kept : Frame s x k d t) (distinct : y ≠ x)
    (absent : (s y).own k = none) (child : (s y).proto = some x) :
    Resolves t k y 2 (some d) :=
  .parent (by rw [kept.others y distinct, absent]) (by rw [kept.others y distinct, child]) kept.own

theorem Frame.readonly (kept : Frame s x k d t) (h : Hooks) (receiver value : Val)
    {old : Val} (data : d.kind = .data old false) :
    ordinaryGet h 1 x k receiver t = some ⟨t, .ok old, []⟩ ∧
    ordinarySet h 1 x k value receiver t = some ⟨t, .ok false, []⟩ ∧
    requireSet (ordinarySet h 1 x k value receiver) t =
      some ⟨t, .error (.error .typeError), []⟩ := by
  refine ⟨?_, ?_, kept.own.readonly data 0⟩
  · simpa [readDescriptor, data, ret] using (kept.own.get (hooks := h) (self := receiver) 0)
  · simpa [setDescriptor, data, ret] using
      (kept.own.set (hooks := h) (self := receiver) (v := value) 0)

theorem Frame.accessor (kept : Frame s x k d t) (h : Hooks) (receiver value : Val)
    {g a : Ref} (methods : d.kind = .accessor (some g) (some a)) :
    ordinaryGet h 1 x k receiver t = call h g receiver [] t ∧
    ordinarySet h 1 x k value receiver t =
      (do let _ ← call h a receiver [value]; ret true) t := by
  constructor
  · simpa [readDescriptor, methods] using (kept.own.get (hooks := h) (self := receiver) 0)
  · simpa [setDescriptor, methods] using
      (kept.own.set (hooks := h) (self := receiver) (v := value) 0)

theorem Frame.no_methods (kept : Frame s x k d t) (h : Hooks) (receiver value : Val)
    (empty : d.kind = .accessor none none) :
    ordinaryGet h 1 x k receiver t = some ⟨t, .ok .undef, []⟩ ∧
    ordinarySet h 1 x k value receiver t = some ⟨t, .ok false, []⟩ := by
  constructor
  · simpa [readDescriptor, empty, ret] using (kept.own.get (hooks := h) (self := receiver) 0)
  · simpa [setDescriptor, empty, ret] using
      (kept.own.set (hooks := h) (self := receiver) (v := value) 0)

end ECMA.Objects.Define
