import ResourcePromise
import AsyncRead

/- Scope-local object literals with computed method names. The two
   well-known symbols, Promise, and SuppressedError are unmodified.
   Object.prototype has neither disposal key. Its empty projection in
   this model is sufficient because the only reads are these keys.
   Each resource captures the same bigint parameter and mutable log.
   An async body has no internal awaits or references to its receiver. -/
namespace ECMA.Resources
open Objects
open AsyncFunctions (Arithmetic)

def xName : Ident := Source.letters "x"
def logName : Ident := Source.letters "log"

def locals (x log : Int) : Effect.Store :=
  Effect.put (Effect.put (fun _ => 0) xName x) logName log

structure Code where
  write : Arithmetic
  fault : Option Arithmetic
  deriving DecidableEq

def Code.valid (code : Code) : Prop :=
  code.write.names ⊆ [xName,logName] ∧
  (code.fault.map Arithmetic.names).getD [] ⊆ [xName,logName]

instance (code : Code) : Decidable code.valid := by unfold Code.valid; infer_instance

def Code.call (x log : Int) (code : Code) : Int × Except Abrupt Val :=
  let next := code.write.eval (locals x log)
  (next, match code.fault with
    | none => .ok .undef
    | some e => .error (.thrown (.big (e.eval (locals x next)))))

theorem Code.write_agrees (x log : Int) (code : Code) (ok : code.valid) :
    Effect.evaluate [xName,logName] [] (locals x log) code.write.expr =
      some (.ok (.big (code.call x log).1)) := code.write.agrees _ ok.1

theorem Code.throw_agrees (x log : Int) (code : Code) (ok : code.valid)
    {e : Arithmetic} (fault : code.fault = some e) :
    ∃ n, Effect.evaluate [xName,logName] [] (locals x (code.call x log).1) e.expr =
      some (.ok (.big n)) ∧ (code.call x log).2 = .error (.thrown (.big n)) := by
  have closed := ok.2
  rw [fault] at closed
  exact ⟨_,e.agrees _ closed,by simp [Code.call,fault]⟩

def handlers (x : Int) : Handlers Code Int where
  sync b log := b.code.call x log
  async b log := let (next,out) := b.code.call x log; (next,.settled (raised out))

inductive Literal where
  | nullish (hint : Hint)
  | object (kind : Method) (code : Code)
  deriving DecidableEq

structure Decl where
  name : Ident
  value : Literal
  deriving DecidableEq

def Literal.valid : Literal → Bool
  | .nullish _ => true
  | .object _ code => decide code.valid

def symbols : Symbols := ⟨0,1⟩

-- 0 denotes the built-in then function, 1 the enclosing promise,
-- 2 the SuppressedError prototype, 3 an engine-error placeholder.
-- Source programs throw only bigint values, never engine errors.
def receiver (i : Nat) : Ref := 4 + i*2
def method (i : Nat) : Ref := receiver i + 1

theorem separate {i j : Nat} (before : i < j) : method i < receiver j := by
  change 4 + i*2 + 1 < (4 + j*2 : Nat)
  omega

def Literal.entry (i : Nat) : Literal → Option (Entry Code)
  | .nullish .sync => none
  | .nullish .async => some .empty
  | .object kind code => some (.resource ⟨receiver i,method i,kind,code⟩)

def Literal.layout (i : Nat) (h : Heap) : Literal → Heap
  | .nullish _ => h
  | .object kind _ =>
    let key := if kind == .async then symbols.asyncDispose else symbols.dispose
    put h (receiver i) { props := [(.sym key,⟨.data (.ref (method i)) true,true,true⟩)] }

private def lookup (i : Nat) : Proxy.Dispatch :=
  Proxy.ordinary (fun _ _ _ => unsupported) (fun p => p == method i) 1

-- Execute the same GetMethod and Register operations as for general
-- resources. A fresh literal's only callable property is its method.
def Literal.register (i : Nat) (stack : Stack Code) : Literal → Action (Stack Code)
  | .nullish hint => acquire symbols (lookup i) (fun _ => ⟨.big 0,none⟩) hint (.prim .null) stack
  | .object kind code => fun h =>
    let hint := if kind == .sync then Hint.sync else Hint.async
    acquire symbols (lookup i) (fun _ => code) hint (.ref (receiver i)) stack
      ((Literal.object kind code).layout i h)

theorem Literal.registered (i : Nat) (stack : Stack Code) (v : Literal) (h : Heap) :
    v.register i stack h = some ⟨v.layout i h,.ok ((v.entry i).toList ++ stack),[]⟩ := by
  cases v with
  | nullish hint => cases hint <;> rfl
  | object kind code =>
    cases kind <;> simp [register,layout,entry,acquire,getMethod,Proxy.method,lookup,Proxy.ordinary,
      ordinaryGet,Bind.bind,bindAction,pure,ret,current,Obj.own,symbols,List.lookup,Val.undef,
      show (Key.sym 1 == Key.sym 0) = false from rfl]

def entries : List Decl → Nat → Stack Code
  | [],_ => []
  | d :: tail,i => (d.value.entry i).toList ++ entries tail (i+1)

def objects : List Decl → Nat → Heap → Heap
  | [],_,h => h
  | d :: tail,i,h => objects tail (i+1) (d.value.layout i h)

def prepare : List Decl → Nat → Stack Code → Action (Stack Code)
  | [],_,stack => ret stack
  | d :: tail,i,stack => do
    let added ← d.value.register i stack
    prepare tail (i+1) added

theorem prepared (ds : List Decl) (i : Nat) (stack : Stack Code) (h : Heap) :
    prepare ds i stack h = some ⟨objects ds i h,.ok ((entries ds i).reverse ++ stack),[]⟩ := by
  induction ds generalizing i stack h with
  | nil => rfl
  | cons d tail ih =>
    have rev : (d.value.entry i).toList.reverse = (d.value.entry i).toList := by
      cases d.value.entry i <;> rfl
    simp [prepare,entries,objects,Bind.bind,bindAction,Literal.registered,ih,rev]

end ECMA.Resources
