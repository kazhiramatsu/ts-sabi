import ObjectKeys

/- ECMA-262 (2025), §§7.3.10, 7.3.19, 10.5.8–9, 10.5.11, 10.5.14.
   The proxy slots are captured at entry. Targets have ordinary, inert
   descriptor and key queries. GetMethod and array-like element reads can
   invoke accessors. Only get, set and ownKeys are modelled. Callability
   and user function bodies come from the surrounding runtime. -/
namespace ECMA.Objects

inductive Proxy where
  | live (target handler : Ref)
  | revoked

namespace Proxy

structure Dispatch where
  hooks : Hooks
  callable : Ref → Bool
  get : Ref → Key → Val → Action Val
  set : Ref → Key → Val → Val → Action Bool

-- This adapter assumes an ordinary receiver on a forwarded data write.
-- Use Proxy.Context.methods from ObjectProxyAssign for a proxy receiver.
def ordinary (hooks : Hooks) (callable : Ref → Bool) (fuel : Nat) : Dispatch :=
  ⟨hooks, callable, ordinaryGet hooks fuel, ordinarySet hooks fuel⟩

def getKey : Key := .str [103, 101, 116]
def setKey : Key := .str [115, 101, 116]
def ownKeysKey : Key := .str [111, 119, 110, 75, 101, 121, 115]
def lengthKey : Key := .str [108, 101, 110, 103, 116, 104]

-- GetMethod must see the handler as its receiver. Even a missing trap
-- can be the result of a getter that changed the heap.
def method (d : Dispatch) (handler : Ref) (name : Key) : Action (Option Ref) := do
  match ← d.get handler name (.ref handler) with
  | .prim .undef | .prim .null => ret none
  | .ref trap => if d.callable trap then ret (some trap) else typeError
  | _ => typeError

def dispatch (p : Proxy) (d : Dispatch) (name : Key) (args : List Val)
    (fallback : Ref → Action α) (after : Ref → Val → Action α) : Action α :=
  match p with
  | .revoked => typeError
  | .live target handler => do
    let some trap ← method d handler name | fallback target
    let result ← call d.hooks trap (.ref handler) (.ref target :: args)
    after target result

private def check (verdict : Heap → Except Abrupt α) : Action α :=
  fun s => some ⟨s, verdict s, []⟩

def getResult (desc : Option Descriptor) (result : Val) : Except Abrupt Val :=
  let valid := match desc with
    | some ⟨.data old false, _, false⟩ => result.same old
    | some ⟨.accessor none _, _, false⟩ => result.same .undef
    | _ => true
  if valid then .ok result else .error (.error .typeError)

def setResult (desc : Option Descriptor) (v result : Val) : Except Abrupt Bool :=
  if !result.truth then .ok false else
    let valid := match desc with
      | some ⟨.data old false, _, false⟩ => v.same old
      | some ⟨.accessor _ none, _, false⟩ => false
      | _ => true
    if valid then .ok true else .error (.error .typeError)

def get (p : Proxy) (d : Dispatch) (k : Key) (receiver : Val) : Action Val :=
  p.dispatch d getKey [k.value, receiver] (fun t => d.get t k receiver)
    fun t result => check fun s => getResult ((s t).own k) result

-- A falsy trap result is the internal method's false. The caller may
-- separately use requireSet to implement a strict assignment.
def set (p : Proxy) (d : Dispatch) (k : Key) (v receiver : Val) : Action Bool :=
  p.dispatch d setKey [k.value, v, receiver] (fun t => d.set t k v receiver)
    fun t result => check fun s => setResult ((s t).own k) v result

-- ToLength for the supported primitive conversions. Coercion of objects
-- and numeric strings requires facilities outside this model.
def numberLength (n : JSNumber) : Nat :=
  if n.isNaN || n.negative then 0
  else if n.isFinite then min n.asInt.toNat (2^53 - 1)
  else 2^53 - 1

def toLength : Val → Action Nat
  | .prim (.big _) | .prim (.sym _) => typeError
  | .prim x => match number? x with
    | none => unsupported
    | some n => ret (numberLength n)
  | .ref _ => unsupported

def asKey : Val → Option Key
  | .prim (.str s) => some (.str s)
  | .prim (.sym i) => some (.sym i)
  | _ => none

-- Fail on an invalid key before reading the next element. Duplicate
-- keys, in contrast, are checked only after reading every element.
def elements (d : Dispatch) (source : Ref) : Nat → Nat → Action (List Key)
  | _, 0 => ret []
  | i, n + 1 => do
    let v ← d.get source (.index i) (.ref source)
    let some k := asKey v | typeError
    let rest ← elements d source (i + 1) n
    ret (k :: rest)

def keyList (d : Dispatch) : Val → Action (List Key)
  | .prim _ => typeError
  | .ref source => do
    let len ← d.get source lengthKey (.ref source)
    elements d source 0 (← toLength len)

-- Ordinary targets make the order of descriptor checks unobservable.
-- A non-extensible target requires exact key membership in both directions.
-- The trap's own ordering is retained on success.
def KeysValid (o : Obj) (ks : List Key) : Prop :=
  ks.Nodup ∧
  (∀ k ∈ o.ownKeys, (o.own k).any (fun desc => !desc.configurable) → k ∈ ks) ∧
  (o.extensible = false → (∀ k ∈ o.ownKeys, k ∈ ks) ∧ (∀ k ∈ ks, k ∈ o.ownKeys))

instance (o : Obj) (ks : List Key) : Decidable (KeysValid o ks) := by
  unfold KeysValid
  infer_instance

def keysResult (o : Obj) (ks : List Key) : Except Abrupt (List Key) :=
  if KeysValid o ks then .ok ks else .error (.error .typeError)

def ownKeys (p : Proxy) (d : Dispatch) : Action (List Key) :=
  p.dispatch d ownKeysKey [] (fun t s => ret (s t).ownKeys s) fun t result => do
    let ks ← keyList d result
    check fun s => keysResult (s t) ks

variable {d : Dispatch} {s s₁ s₂ s₃ : Heap} {target handler fn : Ref} {name k : Key}
    {args : List Val} {xs ys zs : List Event} {err : Abrupt}
    {receiver result v : Val} {fallback : Ref → Action α} {after : Ref → Val → Action α}
    {out : Except Abrupt α}

theorem revoked_dispatch :
    revoked.dispatch d name args fallback after s = some ⟨s, .error (.error .typeError), []⟩ := rfl

theorem method_missing (read : d.get handler name (.ref handler) s = some ⟨s₁, .ok v, xs⟩)
    (absent : v = .undef ∨ v = .prim .null) :
    method d handler name s = some ⟨s₁, .ok none, xs⟩ := by
  rcases absent with rfl | rfl <;> simp [method, Bind.bind, bindAction, read, ret, Val.undef]

theorem method_callable
    (read : d.get handler name (.ref handler) s = some ⟨s₁, .ok (.ref fn), xs⟩)
    (allowed : d.callable fn = true) :
    method d handler name s = some ⟨s₁, .ok (some fn), xs⟩ := by
  simp [method, Bind.bind, bindAction, read, allowed, ret]

theorem method_not_callable
    (read : d.get handler name (.ref handler) s = some ⟨s₁, .ok (.ref fn), xs⟩)
    (blocked : d.callable fn = false) :
    method d handler name s = some ⟨s₁, .error (.error .typeError), xs⟩ := by
  simp [method, Bind.bind, bindAction, read, blocked, typeError, abrupt]

theorem lookup_error (lookup : method d handler name s = some ⟨s₁, .error err, xs⟩) :
    (live target handler).dispatch d name args fallback after s =
      some ⟨s₁, .error err, xs⟩ :=
  bind_error lookup _

theorem trap_error (lookup : method d handler name s = some ⟨s₁, .ok (some fn), xs⟩)
    (body : d.hooks fn (.ref handler) (.ref target :: args) s₁ = some ⟨s₂, .error err, ys⟩) :
    (live target handler).dispatch d name args fallback after s =
      some ⟨s₂, .error err, xs ++ .call fn (.ref handler) (.ref target :: args) :: ys⟩ :=
  bind_ok lookup (bind_error (call_result body) _)

theorem forward (lookup : method d handler name s = some ⟨s₁, .ok none, xs⟩)
    (ran : fallback target s₁ = some ⟨s₂, out, ys⟩) :
    (live target handler).dispatch d name args fallback after s =
      some ⟨s₂, out, xs ++ ys⟩ :=
  bind_ok lookup ran

theorem trapped (lookup : method d handler name s = some ⟨s₁, .ok (some fn), xs⟩)
    (body : d.hooks fn (.ref handler) (.ref target :: args) s₁ = some ⟨s₂, .ok result, ys⟩)
    (checked : after target result s₂ = some ⟨s₃, out, zs⟩) :
    (live target handler).dispatch d name args fallback after s =
      some ⟨s₃, out, xs ++ .call fn (.ref handler) (.ref target :: args) :: (ys ++ zs)⟩ :=
  bind_ok lookup (bind_ok (call_result body) checked)

theorem forward_get {r : Except Abrupt Val}
    (lookup : method d handler getKey s = some ⟨s₁, .ok none, xs⟩)
    (ran : d.get target k receiver s₁ = some ⟨s₂, r, ys⟩) :
    (live target handler).get d k receiver s = some ⟨s₂, r, xs ++ ys⟩ :=
  forward lookup ran

theorem forward_set {r : Except Abrupt Bool}
    (lookup : method d handler setKey s = some ⟨s₁, .ok none, xs⟩)
    (ran : d.set target k v receiver s₁ = some ⟨s₂, r, ys⟩) :
    (live target handler).set d k v receiver s = some ⟨s₂, r, xs ++ ys⟩ :=
  forward lookup ran

theorem forward_keys (lookup : method d handler ownKeysKey s = some ⟨s₁, .ok none, xs⟩) :
    (live target handler).ownKeys d s = some ⟨s₁, .ok (s₁ target).ownKeys, xs⟩ := by
  simpa only [List.append_nil, ownKeys] using
    forward (target := target) (args := []) (fallback := fun t s => ret (s t).ownKeys s)
      (after := fun t result => do
        let ks ← keyList d result
        check fun h => keysResult (h t) ks)
      (ys := []) (s₂ := s₁) (out := .ok (s₁ target).ownKeys) lookup rfl

private theorem check_trap (judge : Ref → Val → Heap → Except Abrupt α)
    (lookup : method d handler name s = some ⟨s₁, .ok (some fn), xs⟩)
    (body : d.hooks fn (.ref handler) (.ref target :: args) s₁ = some ⟨s₂, .ok result, ys⟩) :
    (live target handler).dispatch d name args fallback (fun t x => check (judge t x)) s =
      some ⟨s₂, judge target result s₂, xs ++ .call fn (.ref handler) (.ref target :: args) :: ys⟩ := by
  simpa only [List.append_nil] using
    trapped (fallback := fallback) (after := fun t x => check (judge t x)) (s₃ := s₂)
      (zs := []) (out := judge target result s₂) lookup body rfl

theorem trapped_get (lookup : method d handler getKey s = some ⟨s₁, .ok (some fn), xs⟩)
    (body : d.hooks fn (.ref handler) [.ref target, k.value, receiver] s₁ =
      some ⟨s₂, .ok result, ys⟩) :
    (live target handler).get d k receiver s =
      some ⟨s₂, getResult ((s₂ target).own k) result,
        xs ++ .call fn (.ref handler) [.ref target, k.value, receiver] :: ys⟩ :=
  check_trap (fun t r h => getResult ((h t).own k) r) lookup body

theorem trapped_set (lookup : method d handler setKey s = some ⟨s₁, .ok (some fn), xs⟩)
    (body : d.hooks fn (.ref handler) [.ref target, k.value, v, receiver] s₁ =
      some ⟨s₂, .ok result, ys⟩) :
    (live target handler).set d k v receiver s =
      some ⟨s₂, setResult ((s₂ target).own k) v result,
        xs ++ .call fn (.ref handler) [.ref target, k.value, v, receiver] :: ys⟩ :=
  check_trap (fun t r h => setResult ((h t).own k) v r) lookup body

theorem trapped_keys {ks : List Key}
    (lookup : method d handler ownKeysKey s = some ⟨s₁, .ok (some fn), xs⟩)
    (body : d.hooks fn (.ref handler) [.ref target] s₁ = some ⟨s₂, .ok result, ys⟩)
    (read : keyList d result s₂ = some ⟨s₃, .ok ks, zs⟩) :
    (live target handler).ownKeys d s =
      some ⟨s₃, keysResult (s₃ target) ks, xs ++ .call fn (.ref handler) [.ref target] :: (ys ++ zs)⟩ := by
  apply trapped lookup body
  simp [Bind.bind, bindAction, read, check]

theorem get_frozen (old result : Val) (enumerable : Bool) :
    getResult (some ⟨.data old false, enumerable, false⟩) result = .ok result ↔ result = old := by
  simp [getResult, Val.same_iff]

theorem get_no_getter (setter : Option Ref) (result : Val) (enumerable : Bool) :
    getResult (some ⟨.accessor none setter, enumerable, false⟩) result = .ok result ↔
      result = .undef := by
  simp [getResult, Val.same_iff]

theorem set_falsy (desc : Option Descriptor) (v result : Val) (falsy : result.truth = false) :
    setResult desc v result = .ok false := by simp [setResult, falsy]

theorem set_frozen (old v result : Val) (enumerable : Bool) :
    setResult (some ⟨.data old false, enumerable, false⟩) v result = .ok true ↔
      result.truth = true ∧ v = old := by
  cases h : result.truth <;> simp [setResult, h, Val.same_iff]

theorem set_no_setter (getter : Option Ref) (v result : Val) (enumerable : Bool)
    (truthy : result.truth = true) :
    setResult (some ⟨.accessor getter none, enumerable, false⟩) v result =
      .error (.error .typeError) := by
  simp [setResult, truthy]

theorem length_bound (n : JSNumber) : numberLength n ≤ 2^53 - 1 := by
  unfold numberLength
  split
  · exact Nat.zero_le _
  split
  · exact Nat.min_le_right _ _
  · exact Nat.le_refl _

theorem key_iff (v : Val) (k : Key) : asKey v = some k ↔ v = k.value := by
  cases v with
  | prim x => cases x <;> cases k <;> simp [asKey, Key.value]
  | ref => cases k <;> simp [asKey, Key.value]

theorem keys_ok (o : Obj) (ks answer : List Key) :
    keysResult o ks = .ok answer ↔ KeysValid o ks ∧ ks = answer := by
  unfold keysResult
  split <;> simp_all

theorem keys_error (o : Obj) (ks : List Key) :
    keysResult o ks = .error (.error .typeError) ↔ ¬ KeysValid o ks := by
  unfold keysResult
  split <;> simp_all

theorem keys_fixed {o : Obj} {ks : List Key} {desc : Descriptor}
    (valid : KeysValid o ks) (atKey : o.own k = some desc) (fixed : desc.configurable = false) :
    k ∈ ks :=
  valid.2.1 k ((o.has_key k).mpr (by simp [atKey])) (by simp [atKey, fixed])

theorem keys_extensible {o : Obj} (openTarget : o.extensible = true) (ks : List Key) :
    keysResult o ks = .ok ks ↔
      ks.Nodup ∧ ∀ k desc, o.own k = some desc → desc.configurable = false → k ∈ ks := by
  rw [keys_ok, and_iff_left rfl]
  constructor
  · exact fun h => ⟨h.1, fun _ _ atKey fixed => keys_fixed h atKey fixed⟩
  · rintro ⟨nodup, includes⟩
    refine ⟨nodup, ?_, by simp [openTarget]⟩
    intro k _ fixed
    cases atKey : o.own k with
    | none => simp [atKey] at fixed
    | some desc => exact includes k desc atKey (by simpa [atKey] using fixed)

theorem keys_nonextensible {o : Obj} (closed : o.extensible = false) (ks : List Key) :
    keysResult o ks = .ok ks ↔ ks.Nodup ∧ ∀ k, k ∈ ks ↔ (o.own k).isSome := by
  rw [keys_ok, and_iff_left rfl]
  constructor
  · intro h
    obtain ⟨all, only⟩ := h.2.2 closed
    exact ⟨h.1, fun k => Iff.trans ⟨only k, all k⟩ (o.has_key k)⟩
  · rintro ⟨nodup, exactKeys⟩
    have eql (k : Key) : k ∈ ks ↔ k ∈ o.ownKeys := (exactKeys k).trans (o.has_key k).symm
    exact ⟨nodup, fun k present _ => (eql k).mpr present,
      fun _ => ⟨fun k => (eql k).mpr, fun k => (eql k).mp⟩⟩

theorem keys_permutation {o : Obj} (closed : o.extensible = false) (ks : List Key) :
    keysResult o ks = .ok ks ↔ ks.Perm o.ownKeys := by
  rw [keys_nonextensible closed]
  constructor
  · rintro ⟨nd, same⟩
    exact (List.perm_ext_iff_of_nodup nd o.nodup_keys).mpr
      fun k => (same k).trans (o.has_key k).symm
  · exact fun h => ⟨h.symm.nodup o.nodup_keys, fun k => h.mem_iff.trans (o.has_key k)⟩

end Proxy
end ECMA.Objects
