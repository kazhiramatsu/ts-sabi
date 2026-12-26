import ObjectAssign

/- Laws for ordinary lookup, assignment and observable callbacks. Looking up
   an inherited property does not change the original receiver. -/
namespace ECMA.Objects

@[simp] theorem current_bind (s : Heap) (next : Heap → Action α) :
    (current >>= next) s = next s s := by
  change bindAction current next s = _
  simp [bindAction, current]
  cases next s s <;> rfl

@[simp] theorem ret_bind (s : Heap) (v : α) (next : α → Action β) :
    (ret v >>= next) s = next v s := by
  change bindAction (ret v) next s = _
  simp [bindAction, ret]
  cases next v s <;> rfl

theorem own_update (xs : List (Key × Descriptor)) (k : Key) (d : Descriptor) :
    (update k d xs).lookup k = some d := by
  induction xs with
  | nil => simp [update]
  | cons pair rest ih =>
    obtain ⟨a, _⟩ := pair
    by_cases same : k = a
    · simp [update, same]
    · simp [update, same, List.lookup, ih, Bool.beq_eq_decide_eq]

theorem other_update (xs : List (Key × Descriptor)) (k j : Key) (d : Descriptor)
    (ne : j ≠ k) : (update k d xs).lookup j = xs.lookup j := by
  induction xs with
  | nil => simp [update, List.lookup, Bool.beq_eq_decide_eq, ne]
  | cons pair rest ih =>
    obtain ⟨a, b⟩ := pair
    by_cases same : k = a
    · subst a
      simp [update, List.lookup, Bool.beq_eq_decide_eq, ne]
    · simp [update, same, List.lookup, ih]

@[simp] theorem Obj.own_define {k : Key} {d : Descriptor} (o : Obj) : (o.define k d).own k = some d :=
  own_update o.props k d

theorem Obj.own_other {j k : Key} {d : Descriptor} (o : Obj) (ne : j ≠ k) :
    (o.define k d).own j = o.own j := other_update o.props k j d ne

-- A derivation ends at the first descriptor, or a null prototype.
-- Its index is the number of visited objects, including the receiver.
inductive Resolves (s : Heap) (k : Key) : Ref → Nat → Option Descriptor → Prop
  | own (found : (s x).own k = some d) : Resolves s k x 1 (some d)
  | missing (absent : (s x).own k = none) (last : (s x).proto = none) :
      Resolves s k x 1 none
  | parent (absent : (s x).own k = none) (parent : (s x).proto = some y)
      (rest : Resolves s k y n desc) : Resolves s k x (n+1) desc

variable {s t : Heap} {x y : Ref} {k : Key} {v self : Val} {hooks : Hooks}
    {d : Descriptor} {f : Ref} {n : Nat} {xs : List Event} {e : Abrupt} {desc : Option Descriptor}

theorem Resolves.unique {m : Nat} {other : Option Descriptor}
    (a : Resolves s k x n desc) (b : Resolves s k x m other) : n = m ∧ desc = other := by
  induction a generalizing m other <;> cases b <;> grind

def readDescriptor (h : Hooks) (receiver : Val) : Option Descriptor → Action Val
  | none => ret .undef
  | some d =>
    match d.kind with
    | .data value _ => ret value
    | .accessor none _ => ret .undef
    | .accessor (some getter) _ => call h getter receiver []

def setDescriptor (h : Hooks) (key : Key) (value receiver : Val) :
    Option Descriptor → Action Bool
  | none => writeData receiver key value
  | some d =>
    match d.kind with
    | .data _ false | .accessor _ none => ret false
    | .data _ true => writeData receiver key value
    | .accessor _ (some setter) => do
      let _ ← call h setter receiver [value]
      ret true

theorem Resolves.get (p : Resolves s k x n desc) (extra : Nat) :
    ordinaryGet hooks (n + extra) x k self s = readDescriptor hooks self desc s := by
  induction p with
  | own found =>
    rename_i x d
    cases kind : d.kind with
    | data => simp [Nat.succ_add, ordinaryGet, found, readDescriptor, kind]
    | accessor get set => cases get <;> simp [Nat.succ_add, ordinaryGet, found, readDescriptor, kind]
  | missing absent last => simp [Nat.succ_add, ordinaryGet, absent, last, readDescriptor]
  | parent absent parent _ ih => simp [Nat.succ_add, ordinaryGet, absent, parent, ih]

theorem Resolves.set (p : Resolves s k x n desc) (extra : Nat) :
    ordinarySet hooks (n + extra) x k v self s = setDescriptor hooks k v self desc s := by
  induction p with
  | own found =>
    simp [Nat.succ_add, ordinarySet, found, setDescriptor]
    rename_i x d
    cases d.kind with
    | data _ writable => cases writable <;> rfl
    | accessor _ setter => cases setter <;> rfl
  | missing absent last => simp [Nat.succ_add, ordinarySet, absent, last, setDescriptor]
  | parent absent parent _ ih => simp [Nat.succ_add, ordinarySet, absent, parent, ih]

theorem Resolves.getter {setter : Option Ref} {r : Except Abrupt Val}
    (p : Resolves s k x n (some d)) (getter : d.kind = .accessor (some f) setter)
    (body : hooks f self [] s = some ⟨t, r, xs⟩) (extra : Nat) :
    ordinaryGet hooks (n + extra) x k self s =
      some ⟨t, r, .call f self [] :: xs⟩ := by
  rw [p.get, readDescriptor, getter]
  exact call_result body

theorem Resolves.setter_error {getter : Option Ref}
    (p : Resolves s k x n (some d)) (setter : d.kind = .accessor getter (some f))
    (body : hooks f self [v] s = some ⟨t, .error e, xs⟩) (extra : Nat) :
    ordinarySet hooks (n + extra) x k v self s =
      some ⟨t, .error e, .call f self [v] :: xs⟩ := by
  rw [p.set, setDescriptor, setter]
  exact bind_error (call_result body) _

theorem Resolves.setter_ok {getter : Option Ref} {ignored : Val}
    (p : Resolves s k x n (some d)) (setter : d.kind = .accessor getter (some f))
    (body : hooks f self [v] s = some ⟨t, .ok ignored, xs⟩) (extra : Nat) :
    ordinarySet hooks (n + extra) x k v self s =
      some ⟨t, .ok true, .call f self [v] :: xs⟩ := by
  rw [p.set, setDescriptor, setter]
  have h := bind_ok (next := fun _ => ret true) (ys := []) (r := .ok true)
    (u := t) (call_result body) rfl
  simpa only [List.append_nil] using h

theorem Resolves.writable {old : Val} {newDesc : Descriptor}
    (p : Resolves s k x n (some d)) (data : d.kind = .data old true)
    (possible : dataDescriptor (s y) k v = some newDesc) (extra : Nat) :
    ordinarySet hooks (n + extra) x k v (.ref y) s =
      some ⟨put s y ((s y).define k newDesc), .ok true, [.define y k v]⟩ := by
  rw [p.set, setDescriptor, data]
  simp [writeData, possible]
  rfl

theorem Resolves.readonly {old : Val}
    (p : Resolves s k x n (some d)) (data : d.kind = .data old false) (extra : Nat) :
    requireSet (ordinarySet hooks (n + extra) x k v self) s =
      some ⟨s, .error (.error .typeError), []⟩ := by
  have bad : ordinarySet hooks (n + extra) x k v self s = some ⟨s, .ok false, []⟩ := by
    rw [p.set, setDescriptor, data]
    rfl
  exact bind_ok (ys := []) bad rfl

end ECMA.Objects
