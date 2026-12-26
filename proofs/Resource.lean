import ObjectProxy
import PromiseLaws

/- Explicit resource management, ECMA-262 draft §§7.5.1–4.
   https://tc39.es/ecma262/multipage/abstract-operations.html#sec-disposeresources
   The caller supplies distinct well-known symbol identities, ordinary
   or proxy dispatch, and code attached to each method. GetMethod runs
   once at acquisition. The stack retains both receiver and method. -/
namespace ECMA.Resources
open Objects

structure Symbols where
  dispose : Nat
  asyncDispose : Nat

inductive Hint where
  | sync | async
  deriving DecidableEq

inductive Method where
  | sync
  | async
  | fallback
  deriving DecidableEq

structure Binding (α : Type) where
  receiver : Ref
  method : Ref
  kind : Method
  code : α

inductive Entry (α : Type) where
  | empty
  | resource (binding : Binding α)

-- The head of the internal list is the most recent registration.
abbrev Stack (α : Type) := List (Entry α)

def getMethod (symbols : Symbols) (d : Proxy.Dispatch) (value : Ref) (hint : Hint) :
    Action (Method × Ref) := do
  if hint == .async then
    if let some f ← Proxy.method d value (.sym symbols.asyncDispose) then
      return (.async,f)
  let some f ← Proxy.method d value (.sym symbols.dispose) | typeError
  return (if hint == .async then .fallback else .sync,f)

def acquire (symbols : Symbols) (d : Proxy.Dispatch) (code : Ref → α) (hint : Hint)
    (value : Val) (stack : Stack α) : Action (Stack α) := do
  match value with
  | .prim .null | .prim .undef => return if hint == .async then .empty :: stack else stack
  | .prim _ => typeError
  | .ref receiver =>
    let (kind,method) ← getMethod symbols d receiver hint
    return .resource ⟨receiver,method,kind,code method⟩ :: stack

structure Acquired (α : Type) where
  stack : Stack α
  failure : Option Abrupt

-- Stop registration on the first error. Earlier successful bindings
-- still belong to the enclosing scope and must be disposed.
def register (symbols : Symbols) (d : Proxy.Dispatch) (code : Ref → α) (stack : Stack α) :
    List (Hint × Val) → Action (Acquired α)
  | [] => ret ⟨stack,none⟩
  | (hint,value) :: rest => fun h => do
    let first ← acquire symbols d code hint value stack h
    match first.result with
    | .error e => return ⟨first.heap,.ok ⟨stack,some e⟩,first.events⟩
    | .ok added =>
      let more ← register symbols d code added rest first.heap
      return {more with events := first.events ++ more.events}

section
variable {syms : Symbols} {d : Proxy.Dispatch} {code : Ref → α} {stack : Stack α}
    {hint : Hint} {value : Val} {p f : Ref}
    {h t u : Heap} {xs ys : List Objects.Event} {e : Abrupt}

theorem sync_nullish (syms : Symbols) (d : Proxy.Dispatch) (code : Ref → α) (stack : Stack α) :
    acquire syms d code .sync .undef stack = ret stack ∧
    acquire syms d code .sync (.prim .null) stack = ret stack := ⟨rfl,rfl⟩

theorem async_nullish (syms : Symbols) (d : Proxy.Dispatch) (code : Ref → α) (stack : Stack α) :
    acquire syms d code .async .undef stack = ret (.empty :: stack) ∧
    acquire syms d code .async (.prim .null) stack = ret (.empty :: stack) := ⟨rfl,rfl⟩

theorem async_first (hit : Proxy.method d p (.sym syms.asyncDispose) h = some ⟨t,.ok (some f),xs⟩) :
    getMethod syms d p .async h = some ⟨t,.ok (.async,f),xs⟩ := by
  simp [getMethod,Bind.bind,bindAction,hit,pure,ret]

theorem fallback_only (miss : Proxy.method d p (.sym syms.asyncDispose) h = some ⟨t,.ok none,xs⟩)
    (hit : Proxy.method d p (.sym syms.dispose) t = some ⟨u,.ok (some f),ys⟩) :
    getMethod syms d p .async h = some ⟨u,.ok (.fallback,f),xs ++ ys⟩ := by
  simp [getMethod,Bind.bind,bindAction,miss,hit,pure,ret]

theorem async_invalid (bad : Proxy.method d p (.sym syms.asyncDispose) h = some ⟨t,.error e,xs⟩) :
    getMethod syms d p .async h = some ⟨t,.error e,xs⟩ := by
  simp [getMethod,Bind.bind,bindAction,bad]

theorem sync_only (hit : Proxy.method d p (.sym syms.dispose) h = some ⟨t,.ok (some f),xs⟩) :
    getMethod syms d p .sync h = some ⟨t,.ok (.sync,f),xs⟩ := by
  simp [getMethod,Bind.bind,bindAction,hit,pure,ret]

theorem records (hit : getMethod syms d p hint h = some ⟨t,.ok (kind,f),xs⟩)
    (code : Ref → α) (stack : Stack α) :
    acquire syms d code hint (.ref p) stack h =
      some ⟨t,.ok (.resource ⟨p,f,kind,code f⟩ :: stack),xs⟩ := by
  simp [acquire,Bind.bind,bindAction,hit,pure,ret]

theorem register_error (bad : acquire syms d code hint value stack h = some ⟨t,.error e,xs⟩)
    (rest : List (Hint × Val)) :
    register syms d code stack ((hint,value) :: rest) h = some ⟨t,.ok ⟨stack,some e⟩,xs⟩ := by
  simp [register,bad]

theorem register_next {added : Stack α} {rest : List (Hint × Val)} {out : Acquired α}
    (hit : acquire syms d code hint value stack h = some ⟨t,.ok added,xs⟩)
    (later : register syms d code added rest t = some ⟨u,.ok out,ys⟩) :
    register syms d code stack ((hint,value) :: rest) h = some ⟨u,.ok out,xs ++ ys⟩ := by
  simp [register,hit,later]

end

-- Each new failure takes the error position, leaving the previous
-- abrupt completion in the suppressed position. A normal completion
-- (including a return) does not create a SuppressedError.
inductive Reason where
  | single (error : Abrupt)
  | suppressed (error : Abrupt) (older : Reason)

abbrev Completion (α : Type) := Except Reason α

def fail (prior : Completion α) (error : Abrupt) : Completion α :=
  match prior with
  | .ok _ => .error (.single error)
  | .error older => .error (.suppressed error older)

def Reason.list : Reason → List Abrupt
  | .single error => [error]
  | .suppressed error older => error :: older.list

def errors : Completion α → List Abrupt
  | .ok _ => []
  | .error reason => reason.list

theorem errors_fail (prior : Completion α) (error : Abrupt) :
    errors (fail prior error) = error :: errors prior := by cases prior <;> rfl

def errorKey : Key := .str [101,114,114,111,114]
def suppressedKey : Key := .str [115,117,112,112,114,101,115,115,101,100]

def suppressedObject (proto : Ref) (error older : Val) : Obj := {
  proto := some proto
  props := [(errorKey,⟨.data error true,false,true⟩),
    (suppressedKey,⟨.data older true,false,true⟩)] }

def Reason.depth : Reason → Nat
  | .single _ => 0
  | .suppressed _ older => older.depth + 1

-- The resource host reifies engine error kinds as fresh Error objects.
-- Explicit thrown values already have their own identity and are kept.
def reasonValue (engine : Error → Val) : Abrupt → Val
  | .error e => engine e
  | .thrown v => v

def Reason.materialize (engine : Error → Val) (proto first : Ref) (h : Heap) :
    Reason → Heap × Val
  | .single error => (h,reasonValue engine error)
  | .suppressed error older =>
    let (earlier,value) := older.materialize engine proto first h
    let p := first + older.depth
    (put earlier p (suppressedObject proto (reasonValue engine error) value),.ref p)

theorem suppressed_fields (engine : Error → Val) (proto first : Ref) (h : Heap)
    (error : Abrupt) (older : Reason) :
    let (heap,value) := (Reason.suppressed error older).materialize engine proto first h
    let p := first + older.depth
    value = .ref p ∧ (heap p).proto = some proto ∧
      (heap p).own errorKey = some ⟨.data (reasonValue engine error) true,false,true⟩ ∧
      (heap p).own suppressedKey = some
        ⟨.data (older.materialize engine proto first h).2 true,false,true⟩ := by
  simp [Reason.materialize,suppressedObject,Obj.own]
  rfl

theorem Reason.frame (reason : Reason) (engine : Error → Val) (proto first : Ref) (h : Heap)
    {p : Ref} (outside : p < first ∨ first + reason.depth ≤ p) :
    (reason.materialize engine proto first h).1 p = h p := by
  induction reason with
  | single => rfl
  | suppressed error older ih =>
    simp only [depth,Nat.add_succ] at outside
    have different : p ≠ first + older.depth := by
      rcases outside with left | right
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le left (Nat.le_add_right _ _))
      · exact Ne.symm (Nat.ne_of_lt right)
    rw [materialize]
    exact (put_other _ _ different).trans (ih (outside.imp_right Nat.le_of_lt))

end ECMA.Resources
