import ObjectDelete
import ObjectMembership
import ObjectSetResult

/- ECMA-262 (2025), §§10.1.4, 10.5.4, 10.5.7, 10.5.10,
   13.5.1, 20.1.2.20 and 28.1. The proxy wraps an ordinary target.
   Trap lookup and invocation can change the heap. All descriptor and
   extensibility checks below inspect the post-trap state. -/
namespace ECMA.Objects

def stopExtensions (s : Heap) (target : Ref) :=
  put s target {s target with extensible := false}

-- The heap records the change to [[Extensible]]. It is not a property
-- definition, a deletion, or a user callback in the event model.
def ordinaryPreventExtensions (x : Ref) : Action Bool := fun s =>
  ret true (stopExtensions s x)

def objectPreventExtensions (prevent : Ref → Action Bool) : Val → Action Val
  | .prim p => ret (.prim p)
  | .ref x => do
    requireSet (prevent x)
    ret (.ref x)

def reflectPreventExtensions (prevent : Ref → Action Bool) : Val → Action Val
  | .prim _ => typeError
  | .ref x => SetResult.reflect (prevent x)

def deleteStatus (strict : Bool) (operation : Action Bool) : Action Val :=
  if strict then do
    requireSet operation
    ret (.bool true)
  else SetResult.reflect operation

theorem extensions_frame (s : Heap) (x : Ref) :
    let t := stopExtensions s x
    (t x).extensible = false ∧ (t x).props = (s x).props ∧
    (t x).proto = (s x).proto ∧ (t x).privates = (s x).privates ∧
    (∀ y, y ≠ x → t y = s y) ∧ stopExtensions t x = t := by
  simp [stopExtensions]
  refine ⟨fun _ hy => put_other _ _ hy, ?_⟩
  funext y
  by_cases eq : y = x <;> simp [eq]

theorem extensions_closed (s : Heap) (x : Ref) {k : Key} (missing : (s x).own k = none)
    (patch : Define.Patch) : ¬Define.Accepts (stopExtensions s x x) k patch := by
  have miss : (stopExtensions s x x).own k = none := by
    simpa [Obj.own, stopExtensions] using missing
  rw [Define.absent_iff miss]
  simp [stopExtensions]

theorem deleted_no_recreate (s : Heap) (x : Ref) (k : Key) (patch : Define.Patch) :
    let t := stopExtensions s x
    ¬Define.Accepts (Delete.remove t x k x) k patch := by
  dsimp only
  rw [(Delete.frame (stopExtensions s x) x k).redefine]
  simp [stopExtensions]

theorem extensions_caller {prevent : Ref → Action Bool} {s t : Heap} {x : Ref}
    {status : Except Abrupt Bool} {events : List Event}
    (ran : prevent x s = some ⟨t, status, events⟩) :
    objectPreventExtensions prevent (.ref x) s =
      some ⟨t, SetResult.promote true (.ref x) status, events⟩ ∧
    reflectPreventExtensions prevent (.ref x) s =
      some ⟨t, SetResult.promote false (.ref x) status, events⟩ :=
  ⟨SetResult.caller ran true (.ref x), SetResult.caller ran false (.ref x)⟩

theorem delete_caller {operation : Action Bool} {s t : Heap} {status : Except Abrupt Bool}
    {events : List Event} (ran : operation s = some ⟨t, status, events⟩) (strict : Bool) :
    deleteStatus strict operation s =
      some ⟨t, SetResult.promote strict (.bool true) status, events⟩ :=
  SetResult.caller ran strict _

theorem delete_ordinary (s : Heap) (x : Ref) (k : Key) (strict : Bool) :
    deleteStatus strict (ordinaryDelete x k) s =
      (if strict then Delete.Method.strict else .reflect).invoke x k s := by
  unfold deleteStatus Delete.Method.invoke SetResult.reflect requireSet
  cases strict <;> cases h : ordinaryDelete x k s with
  | none => simp [Bind.bind, bindAction, h]
  | some out =>
    obtain ⟨t, result, events⟩ := out
    cases result with
    | ok b => cases b <;> simp [Bind.bind, bindAction, h, ret, typeError, abrupt]
    | error => simp [Bind.bind, bindAction, h]

def Proxy.hasKey : Key := .str [104,97,115]
def Proxy.deleteKey : Key := .str [100,101,108,101,116,101,80,114,111,112,101,114,116,121]
def Proxy.preventKey : Key := .str [112,114,101,118,101,110,116,69,120,116,101,110,115,105,111,110,115]

-- The same restriction controls a false has result and a true delete
-- result. Inherited keys do not impose this restriction.
def Proxy.canHide (o : Obj) (k : Key) : Bool :=
  match o.own k with
  | none => true
  | some d => d.configurable && o.extensible

def Proxy.Protected (o : Obj) (k : Key) : Prop :=
  ∃ d, o.own k = some d ∧ (d.configurable = false ∨ o.extensible = false)

theorem Proxy.protected_iff (o : Obj) (k : Key) :
    Proxy.Protected o k ↔ Proxy.canHide o k = false := by
  cases h : o.own k with
  | none => simp [Proxy.Protected, Proxy.canHide, h]
  | some d =>
    cases c : d.configurable <;> simp [Proxy.Protected, Proxy.canHide, h, c]

def Proxy.hasResult (o : Obj) (k : Key) (answer : Val) : Except Abrupt Bool :=
  if answer.truth then .ok true
  else if Proxy.canHide o k then .ok false else .error (.error .typeError)

def Proxy.deleteResult (o : Obj) (k : Key) (answer : Val) : Except Abrupt Bool :=
  if !answer.truth then .ok false
  else if Proxy.canHide o k then .ok true else .error (.error .typeError)

def Proxy.preventResult (o : Obj) (answer : Val) : Except Abrupt Bool :=
  if answer.truth && o.extensible then .error (.error .typeError) else .ok answer.truth

theorem Proxy.has_forbidden (o : Obj) (k : Key) (answer : Val) :
    Proxy.hasResult o k answer = .error (.error .typeError) ↔
      answer.truth = false ∧ Proxy.Protected o k := by
  cases a : answer.truth <;> cases h : Proxy.canHide o k <;>
    simp [Proxy.hasResult, Proxy.protected_iff, a, h]

theorem Proxy.delete_forbidden (o : Obj) (k : Key) (answer : Val) :
    Proxy.deleteResult o k answer = .error (.error .typeError) ↔
      answer.truth = true ∧ Proxy.Protected o k := by
  cases a : answer.truth <;> cases h : Proxy.canHide o k <;>
    simp [Proxy.deleteResult, Proxy.protected_iff, a, h]

theorem Proxy.prevent_succeeds (o : Obj) (answer : Val) :
    Proxy.preventResult o answer = .ok true ↔ answer.truth = true ∧ o.extensible = false := by
  cases a : answer.truth <;> cases h : o.extensible <;> simp [Proxy.preventResult, a, h]

private def verdict (judge : Obj → Val → Except Abrupt Bool) (x : Ref) (v : Val) :
    Action Bool := fun s => some ⟨s, judge (s x) v, []⟩

def Proxy.has (p : Proxy) (d : Proxy.Dispatch) (fuel : Nat) (k : Key) : Action Bool :=
  p.dispatch d Proxy.hasKey [k.value] (fun t => inOperator k fuel (.ref t))
    (verdict (fun o => Proxy.hasResult o k))

def Proxy.deleteProperty (p : Proxy) (d : Proxy.Dispatch) (k : Key) : Action Bool :=
  p.dispatch d Proxy.deleteKey [k.value] (fun t => ordinaryDelete t k)
    (verdict (fun o => Proxy.deleteResult o k))

def Proxy.preventExtensions (p : Proxy) (d : Proxy.Dispatch) : Action Bool :=
  p.dispatch d Proxy.preventKey [] ordinaryPreventExtensions (verdict Proxy.preventResult)

variable {s t u : Heap} {d : Proxy.Dispatch} {target handler fn : Ref} {args : List Val}
    {lookupLog bodyLog : List Event} {key name : Key} {result : Val} {status : Except Abrupt Bool}
    {fuel : Nat} {err : Abrupt}

private theorem verdict_after_trap (fallback : Ref → Action Bool) (judge : Obj → Val → Except Abrupt Bool)
    (lookup : Proxy.method d handler name s = some ⟨t, .ok (some fn), lookupLog⟩)
    (body : d.hooks fn (.ref handler) (.ref target :: args) t = some ⟨u, .ok result, bodyLog⟩) :
    (Proxy.live target handler).dispatch d name args fallback (verdict judge) s =
      some ⟨u, judge (u target) result,
        lookupLog ++ .call fn (.ref handler) (.ref target :: args) :: bodyLog⟩ := by
  simpa only [List.append_nil] using
    Proxy.trapped (fallback := fallback) (after := verdict judge)
      (zs := []) (s₃ := u) (out := judge (u target) result) lookup body rfl

theorem Proxy.trapped_has
    (lookup : Proxy.method d handler Proxy.hasKey s = some ⟨t, .ok (some fn), lookupLog⟩)
    (body : d.hooks fn (.ref handler) [.ref target, key.value] t = some ⟨u, .ok result, bodyLog⟩) :
    (Proxy.live target handler).has d fuel key s =
      some ⟨u, Proxy.hasResult (u target) key result,
        lookupLog ++ .call fn (.ref handler) [.ref target, key.value] :: bodyLog⟩ :=
  verdict_after_trap _ _ lookup body

theorem Proxy.trapped_delete
    (lookup : Proxy.method d handler Proxy.deleteKey s = some ⟨t, .ok (some fn), lookupLog⟩)
    (body : d.hooks fn (.ref handler) [.ref target, key.value] t = some ⟨u, .ok result, bodyLog⟩) :
    (Proxy.live target handler).deleteProperty d key s =
      some ⟨u, Proxy.deleteResult (u target) key result,
        lookupLog ++ .call fn (.ref handler) [.ref target, key.value] :: bodyLog⟩ :=
  verdict_after_trap _ _ lookup body

theorem Proxy.trapped_prevent
    (lookup : Proxy.method d handler Proxy.preventKey s = some ⟨t, .ok (some fn), lookupLog⟩)
    (body : d.hooks fn (.ref handler) [.ref target] t = some ⟨u, .ok result, bodyLog⟩) :
    (Proxy.live target handler).preventExtensions d s =
      some ⟨u, Proxy.preventResult (u target) result,
        lookupLog ++ .call fn (.ref handler) [.ref target] :: bodyLog⟩ :=
  verdict_after_trap _ _ lookup body

theorem Proxy.forward_has
    (lookup : Proxy.method d handler Proxy.hasKey s = some ⟨t, .ok none, lookupLog⟩)
    (ran : inOperator key fuel (.ref target) t = some ⟨u, status, bodyLog⟩) :
    (Proxy.live target handler).has d fuel key s = some ⟨u, status, lookupLog ++ bodyLog⟩ :=
  Proxy.forward lookup ran

theorem Proxy.forward_delete
    (lookup : Proxy.method d handler Proxy.deleteKey s = some ⟨t, .ok none, lookupLog⟩)
    (ran : ordinaryDelete target key t = some ⟨u, status, bodyLog⟩) :
    (Proxy.live target handler).deleteProperty d key s = some ⟨u, status, lookupLog ++ bodyLog⟩ :=
  Proxy.forward lookup ran

theorem Proxy.forward_prevent
    (lookup : Proxy.method d handler Proxy.preventKey s = some ⟨t, .ok none, lookupLog⟩) :
    (Proxy.live target handler).preventExtensions d s =
      some ⟨stopExtensions t target, .ok true, lookupLog⟩ := by
  simpa only [Proxy.preventExtensions, List.append_nil] using Proxy.forward (args := []) (after := verdict Proxy.preventResult)
    (fallback := ordinaryPreventExtensions) (target := target) (s₂ := stopExtensions t target)
    (out := .ok true) (ys := []) lookup rfl

theorem Proxy.revoked_visibility (d : Proxy.Dispatch) (s : Heap) (fuel : Nat) (key : Key) :
    Proxy.revoked.has d fuel key s = some ⟨s, .error (.error .typeError), []⟩ ∧
    Proxy.revoked.deleteProperty d key s = some ⟨s, .error (.error .typeError), []⟩ ∧
    Proxy.revoked.preventExtensions d s = some ⟨s, .error (.error .typeError), []⟩ := ⟨rfl,rfl,rfl⟩

-- The trap may have actually removed the descriptor and still return
-- false. Neither API reverses the removal or its other effects.
theorem Proxy.delete_refused
    (lookup : Proxy.method d handler Proxy.deleteKey s = some ⟨t, .ok (some fn), lookupLog⟩)
    (body : d.hooks fn (.ref handler) [.ref target, key.value] t = some ⟨u, .ok result, bodyLog⟩)
    (refused : result.truth = false) :
    let op := (Proxy.live target handler).deleteProperty d key
    let log := lookupLog ++ .call fn (.ref handler) [.ref target, key.value] :: bodyLog
    deleteStatus true op s = some ⟨u, .error (.error .typeError), log⟩ ∧
    deleteStatus false op s = some ⟨u, .ok (.bool false), log⟩ := by
  have hit := Proxy.trapped_delete lookup body
  have denied : Proxy.deleteResult (u target) key result = .ok false := by
    simp [Proxy.deleteResult, refused]
  rw [denied] at hit
  exact ⟨delete_caller hit true, delete_caller hit false⟩

end ECMA.Objects
