import ObjectOrdinary

/- ECMA-262 (2025) §§7.3.26–33, 9.2, 13.3.7 and 15.7.14.
   Private Names have identity independent of their spelling and of the
   public property namespace. The host permits private elements. Class
   evaluation supplies fresh addresses and disjoint name ranges. -/
namespace ECMA.Objects

-- Each evaluation of a class consumes a fresh interval, including a
-- re-evaluation of the same source. A getter/setter pair shares a name.
structure PrivateScope where
  first : PrivateName
  labels : List (List UInt16)

def PrivateScope.limit (scope : PrivateScope) := scope.first + scope.labels.length

def PrivateScope.name (scope : PrivateScope) (label : List UInt16) : PrivateName :=
  scope.first + scope.labels.idxOf label

def resolvePrivate : List PrivateScope → List UInt16 → Option PrivateName
  | [], _ => none
  | scope :: outer, label =>
    if label ∈ scope.labels then some (scope.name label) else resolvePrivate outer label

theorem resolvePrivate_here {scope : PrivateScope} (outer : List PrivateScope)
    {label : List UInt16} (localName : label ∈ scope.labels) :
    resolvePrivate (scope :: outer) label = some (scope.name label) := by
  simp [resolvePrivate, localName]

theorem resolvePrivate_outer {scope : PrivateScope} (outer : List PrivateScope)
    {label : List UInt16} (outside : label ∉ scope.labels) :
    resolvePrivate (scope :: outer) label = resolvePrivate outer label := by
  simp [resolvePrivate, outside]

theorem PrivateScope.distinct {scope : PrivateScope} {a b : List UInt16}
    (ha : a ∈ scope.labels) (hb : b ∈ scope.labels) (different : a ≠ b) :
    scope.name a ≠ scope.name b := by
  intro eq
  have index := Nat.add_left_cancel eq
  have left := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
  have right := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
  exact different (left.symm.trans (by simpa only [index] using right))

theorem PrivateScope.fresh {prior next : PrivateScope} (fresh : prior.limit ≤ next.first)
    {a : List UInt16} (declared : a ∈ prior.labels) (b : List UInt16) :
    prior.name a ≠ next.name b := by
  have bound := List.idxOf_lt_length_iff.mpr declared
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left bound prior.first)
    (Nat.le_trans fresh (Nat.le_add_right _ _)))

-- Unlike ordinary property operations, none of these dispatches a
-- proxy trap or consults the prototype. The receiver itself owns the slot.
def privateFind (s : Heap) (x : Ref) (name : PrivateName) : Option Priv :=
  (s x).privates.lookup name

def privateIn (name : PrivateName) : Val → Action Bool
  | .prim _ => typeError
  | .ref x => fun s => ret (privateFind s x name).isSome s

def privateAdd (x : Ref) (name : PrivateName) (entry : Priv) : Action Unit := fun s =>
  match privateFind s x name with
  | some _ => typeError s
  | none => commit x { s x with privates := (s x).privates ++ [(name, entry)] }
      (.privateAdd x name) s

def privateGet (hooks : Hooks) (receiver : Val) (name : PrivateName) : Action Val :=
  match receiver with
  | .prim _ => typeError
  | .ref x => fun s =>
    match privateFind s x name with
    | some (.field v) => ret v s
    | some (.method f) => ret (.ref f) s
    | some (.accessor (some getter) _) => call hooks getter receiver [] s
    | _ => typeError s

private def replaceField (name : PrivateName) (v : Val) :
    List (PrivateName × Priv) → List (PrivateName × Priv)
  | [] => []
  | (n, e) :: rest =>
    if name = n then (name, .field v) :: rest else (n, e) :: replaceField name v rest

def privateSet (hooks : Hooks) (receiver : Val) (name : PrivateName) (v : Val) :
    Action Unit :=
  match receiver with
  | .prim _ => typeError
  | .ref x => fun s =>
    match privateFind s x name with
    | some (.field _) =>
      commit x { s x with privates := replaceField name v (s x).privates } (.privateSet x name v) s
    | some (.accessor _ (some setter)) =>
      (call hooks setter receiver [v] >>= fun _ => ret ()) s
    | _ => typeError s

variable {s : Heap} {x y : Ref} {n m : PrivateName} {entry : Priv} {v : Val}

theorem privateFind_receiver {other : Heap} (same : (s x).privates = (other y).privates) :
    privateFind s x n = privateFind other y n := by simp [privateFind, same]

theorem private_wrong_brand (hooks : Hooks) (v : Val) (miss : privateFind s x n = none) :
    privateIn n (.ref x) s = ret false s ∧
    privateGet hooks (.ref x) n s = typeError s ∧ privateSet hooks (.ref x) n v s = typeError s := by
  simp [privateIn, privateGet, privateSet, miss]

-- Any wrapper, including a proxy, is a distinct receiver. A branded
-- target can be read without granting the wrapper access to its slot.
theorem private_no_forward (hooks : Hooks) (next : Val) (hit : privateFind s x n = some (.field v))
    (miss : privateFind s y n = none) :
    x ≠ y ∧ privateGet hooks (.ref x) n s = ret v s ∧
      privateGet hooks (.ref y) n s = typeError s ∧ privateSet hooks (.ref y) n next s = typeError s := by
  refine ⟨?_, by simp [privateGet, hit], (private_wrong_brand hooks next miss).2⟩
  rintro rfl
  simp [miss] at hit

theorem privateAdd_duplicate (replacement : Priv) (hit : privateFind s x n = some entry) :
    privateAdd x n replacement s = typeError s := by simp [privateAdd, hit]

theorem private_method (hooks : Hooks) (next : Val) {fn : Ref}
    (hit : privateFind s x n = some (.method fn)) :
    privateGet hooks (.ref x) n s = ret (.ref fn) s ∧
      privateSet hooks (.ref x) n next s = typeError s := by
  simp [privateGet, privateSet, hit]

theorem private_getter (hooks : Hooks) {getter : Ref} {setter : Option Ref}
    (hit : privateFind s x n = some (.accessor (some getter) setter)) :
    privateGet hooks (.ref x) n s = call hooks getter (.ref x) [] s := by
  simp [privateGet, hit]

theorem private_setter (hooks : Hooks) (v : Val) {setter : Ref} {getter : Option Ref}
    (hit : privateFind s x n = some (.accessor getter (some setter))) :
    privateSet hooks (.ref x) n v s =
      (call hooks setter (.ref x) [v] >>= fun _ => ret ()) s := by
  simp [privateSet, hit]

private theorem replaceField_lookup (xs : List (PrivateName × Priv)) (v : Val) :
    (replaceField n v xs).lookup m =
      if m = n then (xs.lookup n).map (fun _ => Priv.field v) else xs.lookup m := by
  induction xs with
  | nil => simp [replaceField]
  | cons p tail ih =>
    obtain ⟨k, e⟩ := p
    by_cases hk : n = k
    · subst k
      by_cases same : m = n
      · subst m; simp [replaceField]
      · simp [replaceField, List.lookup_cons, same, beq_eq_false_iff_ne.mpr same]
    · by_cases isK : m = k
      · subst m; simp [replaceField, hk, Ne.symm hk]
      · by_cases same : m = n
        · subst m; simp [replaceField, List.lookup_cons, hk, beq_eq_false_iff_ne.mpr hk, ih]
        · simp [replaceField, List.lookup_cons, hk, same, ih]

-- A successful field write changes exactly one private slot. In
-- particular it leaves public descriptors and all other objects alone.
theorem private_field_write (hooks : Hooks) (next : Val)
    (hit : privateFind s x n = some (.field v)) :
    ∃ t, privateSet hooks (.ref x) n next s = some ⟨t, .ok (), [.privateSet x n next]⟩ ∧
      privateGet hooks (.ref x) n t = ret next t ∧
      (t x).props = (s x).props ∧ (t x).proto = (s x).proto ∧
      (∀ y, y ≠ x → t y = s y) ∧
      (∀ m, m ≠ n → privateFind t x m = privateFind s x m) := by
  let t := put s x { s x with privates := replaceField n next (s x).privates }
  have updated : privateFind t x n = some (.field next) := by
    unfold privateFind at hit ⊢
    simp [t, replaceField_lookup, hit]
  refine ⟨t, by simp [privateSet, hit, commit, t], by simp [privateGet, updated],
    by simp [t], by simp [t], fun y hy => put_other _ _ hy, ?_⟩
  intro m ne
  simp [privateFind, t, replaceField_lookup, ne]

-- The object of a class and its public prototype object are distinct.
-- The caller provides fresh locations for them. Heritage is resolved
-- before this step, including checking that a superclass is constructible.
structure ClassRefs where
  ctor : Ref
  prototype : Ref

structure ClassRealm where
  objectPrototype : Ref
  functionPrototype : Ref

inductive Heritage where
  | base
  | nullParent
  | subclass (parent : ClassRefs)

def Heritage.parents (realm : ClassRealm) : Heritage → Ref × Option Ref
  | .base => (realm.functionPrototype, some realm.objectPrototype)
  | .nullParent => (realm.functionPrototype, none)
  | .subclass parent => (parent.ctor, some parent.prototype)

def prototypeKey : Key := .str [112,114,111,116,111,116,121,112,101] -- prototype
def constructorKey : Key := .str [99,111,110,115,116,114,117,99,116,111,114] -- constructor

def linkClass (s : Heap) (realm : ClassRealm) (self : ClassRefs) (heritage : Heritage) : Heap :=
  let (ctorParent, protoParent) := heritage.parents realm
  let proto : Obj := {
    proto := protoParent
    props := [(constructorKey, ⟨.data (.ref self.ctor) true, false, true⟩)] }
  let ctor : Obj := {
    proto := some ctorParent
    props := [(prototypeKey, ⟨.data (.ref self.prototype) false, false, false⟩)] }
  put (put s self.prototype proto) self.ctor ctor

theorem class_chains (s : Heap) (realm : ClassRealm) (self : ClassRefs) (heritage : Heritage)
    (distinct : self.prototype ≠ self.ctor) :
    let t := linkClass s realm self heritage
    (t self.ctor).proto = some (heritage.parents realm).1 ∧
    (t self.prototype).proto = (heritage.parents realm).2 ∧
    (t self.ctor).own prototypeKey = some ⟨.data (.ref self.prototype) false, false, false⟩ ∧
    (t self.prototype).own constructorKey = some ⟨.data (.ref self.ctor) true, false, true⟩ ∧
    (t self.ctor).privates = [] ∧ (t self.prototype).privates = [] := by
  simp [linkClass, distinct, Obj.own]

-- GetSuperBase reads the *current* prototype of the method's home
-- object. A getter or setter receives the actual this value instead.
def superGet (hooks : Hooks) (fuel : Nat) (home : Ref) (k : Key) (receiver : Val) :
    Action Val := fun s =>
  match (s home).proto with
  | none => typeError s
  | some parent => ordinaryGet hooks fuel parent k receiver s

def superSet (hooks : Hooks) (fuel : Nat) (home : Ref) (k : Key) (v receiver : Val) :
    Action Unit := fun s =>
  match (s home).proto with
  | none => typeError s
  | some parent => requireSet (ordinarySet hooks fuel parent k v receiver) s

theorem super_from_home (hooks : Hooks) (fuel : Nat) (k : Key) (v receiver : Val)
    (parent : (s x).proto = some y) :
    superGet hooks fuel x k receiver s = ordinaryGet hooks fuel y k receiver s ∧
    superSet hooks fuel x k v receiver s = requireSet (ordinarySet hooks fuel y k v receiver) s := by
  simp [superGet, superSet, parent]

theorem super_getter (hooks : Hooks) (fuel : Nat) (k : Key) (receiver : Val)
    {getter : Ref} {setter : Option Ref} {enumerable configurable : Bool}
    (parent : (s x).proto = some y)
    (found : (s y).own k = some ⟨.accessor (some getter) setter, enumerable, configurable⟩) :
    superGet hooks (fuel + 1) x k receiver s = call hooks getter receiver [] s := by
  rw [(super_from_home hooks _ k .undef receiver parent).1, ordinaryGet]
  change bindAction current _ s = _
  simp [bindAction, current, found]
  cases call hooks getter receiver [] s <;> rfl

-- A plan is in InitializeInstanceElements order: shared methods and
-- accessor pairs first, then private fields in declaration order.
-- Computed fields run against this before their own slot is added.
inductive PrivateInit where
  | ready (entry : Priv)
  | compute (initializer : Ref)

abbrev PrivatePlan := List (PrivateName × PrivateInit)
abbrev PrivateSlots := List (PrivateName × Priv)

def initializePrivate (hooks : Hooks) (target : Ref) : PrivatePlan → Action Unit
  | [] => ret ()
  | (name, .ready p) :: rest => do
    privateAdd target name p
    initializePrivate hooks target rest
  | (name, .compute fn) :: rest => do
    let v ← call hooks fn (.ref target) []
    privateAdd target name (.field v)
    initializePrivate hooks target rest

theorem initializer_error {hooks : Hooks} {fn : Ref} {t : Heap} {err : Abrupt}
    {events : List Event} (name : PrivateName) (rest : PrivatePlan)
    (threw : hooks fn (.ref x) [] s = some ⟨t, .error err, events⟩) :
    initializePrivate hooks x ((name, .compute fn) :: rest) s =
      some ⟨t, .error err, .call fn (.ref x) [] :: events⟩ := by
  rw [initializePrivate]
  exact bind_error (call_result threw) _

def prepared (slots : PrivateSlots) : PrivatePlan :=
  slots.map fun (name, entry) => (name, .ready entry)

def attachSlots (s : Heap) (x : Ref) (slots : PrivateSlots) :=
  put s x { s x with privates := (s x).privates ++ slots }

def addEvents (x : Ref) (slots : PrivateSlots) : List Event :=
  slots.map fun pair => .privateAdd x pair.1

theorem attachSlots_append (s : Heap) (x : Ref) (a b : PrivateSlots) :
    attachSlots (attachSlots s x a) x b = attachSlots s x (a ++ b) := by
  funext y
  by_cases same : y = x
  · subst y; simp [attachSlots]
  · simp [attachSlots, same]

theorem initialize_prepared (hooks : Hooks) (x : Ref) (slots : PrivateSlots)
    (distinct : (((s x).privates ++ slots).map Prod.fst).Nodup) :
    initializePrivate hooks x (prepared slots) s =
      some ⟨attachSlots s x slots, .ok (), addEvents x slots⟩ := by
  induction slots generalizing s with
  | nil =>
    have same : attachSlots s x [] = s := by
      funext y
      by_cases eq : y = x
      · subst y; simp [attachSlots]
      · simp [attachSlots, eq]
    rw [same]; rfl
  | cons p tail ih =>
    obtain ⟨key, item⟩ := p
    have fresh : privateFind s x key = none := by
      rw [List.map_append, List.map_cons, List.nodup_append] at distinct
      apply List.lookup_eq_none_iff.mpr
      intro pair mem
      apply bne_iff_ne.mpr
      intro eq
      exact distinct.2.2 _ (List.mem_map_of_mem mem) _ List.mem_cons_self eq.symm
    let t := attachSlots s x [(key, item)]
    have add : privateAdd x key item s = some ⟨t, .ok (), [.privateAdd x key]⟩ := by
      simp [privateAdd, fresh, t, attachSlots, commit]
    have unique : (((t x).privates ++ tail).map Prod.fst).Nodup := by
      simpa [t, attachSlots] using distinct
    have step := bind_ok (next := fun _ => initializePrivate hooks x (prepared tail)) add (ih unique)
    simpa only [prepared, List.map_cons, initializePrivate, t, attachSlots_append, addEvents,
      List.cons_append, List.nil_append] using step

theorem attachSlots_brands {slots : PrivateSlots} {own : Priv}
    (inherited : privateFind s x n = some entry) (fresh : privateFind s x m = none)
    (added : slots.lookup m = some own) :
    privateFind (attachSlots s x slots) x n = some entry ∧
    privateFind (attachSlots s x slots) x m = some own := by
  unfold privateFind at *
  simp [attachSlots, List.lookup_append, inherited, fresh, added]

-- In this closed fragment constructors have the default body. Its
-- arguments are evaluated by the caller and are not inspected. The
-- constructor table contains the constructible functions in the heap.
-- Fresh allocation and the class NewTarget are supplied by the caller.
structure ClassCode where
  derived : Bool
  instances : PrivatePlan

abbrev Constructors := Ref → Option ClassCode

def defineClass (hooks : Hooks) (realm : ClassRealm) (self : ClassRefs)
    (heritage : Heritage) (statics instances : PrivatePlan) : Action ClassCode := fun s =>
  let derived := match heritage with
    | .base => false
    | _ => true
  (initializePrivate hooks self.ctor statics >>= fun _ =>
    ret ⟨derived, instances⟩) (linkClass s realm self heritage)

def newInstance (s : Heap) (fresh : Ref) (newTarget : ClassRefs) : Heap :=
  put s fresh { proto := some newTarget.prototype }

private def finishInstance (hooks : Hooks) (plan : PrivatePlan) (obj : Ref) : Action Ref := do
  initializePrivate hooks obj plan
  ret obj

-- The default derived constructor obtains this by invoking the current
-- parent constructor with the original NewTarget. Only the base allocates.
-- Depth counts constructor calls and exhaustion has no JS completion.
def defaultConstruct (hooks : Hooks) (ctors : Constructors) (fresh : Ref)
    (newTarget : ClassRefs) : Nat → Ref → Action Ref
  | 0, _ => unsupported
  | fuel + 1, ctor => fun s =>
    match ctors ctor with
    | none => typeError s
    | some code =>
      if code.derived then
        match (s ctor).proto with
        | none => typeError s
        | some parent =>
          (defaultConstruct hooks ctors fresh newTarget fuel parent >>=
            finishInstance hooks code.instances) s
      else finishInstance hooks code.instances fresh (newInstance s fresh newTarget)

variable {hooks : Hooks} {ctors : Constructors} {fresh ctor parent : Ref}
  {newTarget : ClassRefs} {slots : PrivateSlots} {fuel : Nat}
  {t : Heap} {events : List Event}

private theorem finish_prepared (hooks : Hooks) (x : Ref) (slots : PrivateSlots)
    (distinct : (((s x).privates ++ slots).map Prod.fst).Nodup) :
    finishInstance hooks (prepared slots) x s =
      some ⟨attachSlots s x slots, .ok x, addEvents x slots⟩ := by
  have init := initialize_prepared hooks x slots distinct
  simpa only [finishInstance, List.append_nil] using
    (bind_ok (next := fun _ => ret x) (ys := []) (r := .ok x)
      (u := attachSlots s x slots) init rfl)

theorem construct_base (s : Heap) (hooks : Hooks) (fresh : Ref) (newTarget : ClassRefs) (fuel : Nat)
    (code : ctors ctor = some ⟨false, prepared slots⟩)
    (distinct : (slots.map Prod.fst).Nodup) :
    defaultConstruct hooks ctors fresh newTarget (fuel + 1) ctor s =
      some ⟨attachSlots (newInstance s fresh newTarget) fresh slots, .ok fresh, addEvents fresh slots⟩ := by
  simp only [defaultConstruct, code, Bool.false_eq_true, ↓reduceIte]
  apply finish_prepared
  simpa [newInstance] using distinct

theorem construct_derived (code : ctors ctor = some ⟨true, prepared slots⟩)
    (baseCtor : (s ctor).proto = some parent)
    (returned : defaultConstruct hooks ctors fresh newTarget fuel parent s =
      some ⟨t, .ok x, events⟩)
    (distinct : (((t x).privates ++ slots).map Prod.fst).Nodup) :
    defaultConstruct hooks ctors fresh newTarget (fuel + 1) ctor s =
      some ⟨attachSlots t x slots, .ok x, events ++ addEvents x slots⟩ := by
  simp only [defaultConstruct, code, ↓reduceIte, baseCtor]
  exact bind_ok returned (finish_prepared hooks x slots distinct)

theorem super_constructor_error {plan : PrivatePlan} {err : Abrupt}
    (code : ctors ctor = some ⟨true, plan⟩) (baseCtor : (s ctor).proto = some parent)
    (failed : defaultConstruct hooks ctors fresh newTarget fuel parent s =
      some ⟨t, .error err, events⟩) :
    defaultConstruct hooks ctors fresh newTarget (fuel + 1) ctor s =
      some ⟨t, .error err, events⟩ := by
  simp only [defaultConstruct, code, ↓reduceIte, baseCtor]
  exact bind_error failed _

-- A subclass instance receives both brands as own private slots on
-- the same receiver. The allocation uses the subclass's prototype.
theorem derived_brands (hooks : Hooks) (fresh : Ref) {child : ClassRefs} {own : Priv}
    (baseCtor : (s child.ctor).proto = some parent)
    (baseCode : ctors parent = some ⟨false, prepared [(n, entry)]⟩)
    (childCode : ctors child.ctor = some ⟨true, prepared [(m, own)]⟩)
    (different : n ≠ m) :
    ∃ u, defaultConstruct hooks ctors fresh child 2 child.ctor s =
        some ⟨u, .ok fresh, [.privateAdd fresh n, .privateAdd fresh m]⟩ ∧
      (u fresh).proto = some child.prototype ∧
      privateFind u fresh n = some entry ∧ privateFind u fresh m = some own := by
  have started := construct_base s hooks fresh child 0 baseCode (by simp)
  have made := construct_derived childCode baseCtor started (by
    simp [attachSlots, newInstance, different])
  refine ⟨_, made, by simp [attachSlots, newInstance], ?_⟩
  apply attachSlots_brands
  · simp [privateFind, attachSlots, newInstance]
  · simp [privateFind, attachSlots, newInstance, List.lookup_cons,
      beq_eq_false_iff_ne.mpr (Ne.symm different)]
  · simp

end ECMA.Objects
