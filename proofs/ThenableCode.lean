import Thenable
import AsyncRead

/- A source program creates one promise and attaches a single pure
   narrowing reaction. A class getter is inherited from the prototype.
   When requested, a proxy's get trap forwards to the class instance
   with the proxy as Receiver. The trap and getter call the original
   resolving functions before returning. Their argument expressions
   are total bigint arithmetic and have no external effects. -/
namespace ECMA.Thenables
open Objects
open AsyncFunctions (Arithmetic)
open Promises (Host Resolver Outcome)

def xName : Ident := Source.letters "x"
def logName : Ident := Source.letters "log"
def locals (x log : Int) := Effect.put (Effect.put (fun _ => 0) xName x) logName log

inductive Exit where
  | thrown (reason : Arithmetic)
  | callback (write : Arithmetic) (rejecting : Bool) (value : Arithmetic)
  deriving DecidableEq

structure Program where
  proxy : Option Arithmetic
  getter : Arithmetic
  after : Arithmetic
  exit : Exit
  deriving DecidableEq

def Program.before (p : Program) (x : Int) :=
  match p.proxy with
  | none => 0
  | some write => write.eval (locals x 0)

def Program.during (p : Program) (x : Int) := p.getter.eval (locals x (p.before x))
def Program.resume (p : Program) (x : Int) := p.after.eval (locals x (p.during x))

def Program.finalLog (p : Program) (x : Int) :=
  match p.exit with
  | .thrown _ => p.resume x
  | .callback write _ _ => write.eval (locals x (p.resume x))

def Program.value (p : Program) (x : Int) :=
  match p.exit with
  | .thrown e => e.eval (locals x (p.during x))
  | .callback _ _ value => value.eval (locals x (p.finalLog x))

def Exit.rejecting : Exit → Bool
  | .thrown _ => true
  | .callback _ fails _ => fails

def Exit.deferred : Exit → Bool
  | .thrown _ => false
  | .callback _ _ _ => true

def Program.outcome (p : Program) (x : Int) : Outcome :=
  let n := Val.big (p.value x)
  if p.exit.rejecting then .error (.thrown n) else .ok n

def Program.expressions (p : Program) :=
  p.proxy.toList ++ [p.getter,p.after] ++
    match p.exit with
    | .thrown e => [e]
    | .callback write _ value => [write,value]

def Program.valid (p : Program) : Bool :=
  p.expressions.all fun e => decide (e.names ⊆ [xName,logName])

def Program.Calculates (p : Program) (x : Int) :=
  ∀ e ∈ p.expressions, ∀ log, Effect.Evaluates [xName,logName] [] (locals x log) e.expr
    (.ok (.big (e.eval (locals x log))))

theorem Program.calculates {p : Program} (valid : p.valid) (x : Int) : p.Calculates x := by
  intro e mem log
  have closed := List.all_eq_true.mp valid e mem
  exact Effect.evaluate_sound (e.agrees _ (of_decide_eq_true closed))

namespace Model

-- 0 is Promise.prototype.then. Promises 1 and 2 are the result of
-- the executor and the chained reaction. The log is a private cell
-- of the lexical environment and cannot be accessed from source.
def realm : ClassRealm := ⟨3,4⟩
def box : ClassRefs := ⟨5,6⟩
def target : Ref := 7
def handler : Ref := 8
def wrapper : Ref := 9
def getterId : Ref := 10
def trapId : Ref := 11
def callbackId : Ref := 12
def narrowId : Ref := 13
def logCell : Ref := 14
def effectId : Ref := 15
def outerResolve : Ref := 16
def outerReject : Ref := 17
def logKey : Key := .str [108,111,103]

def receiver (p : Program) : Ref := if p.proxy.isSome then wrapper else target

def classHeap : Heap :=
  let linked := linkClass (fun _ => {}) realm box .base
  let proto := linked box.prototype
  let added := put linked box.prototype {proto with props := proto.props ++
    [(Promises.thenKey,⟨.accessor (some getterId) none,false,true⟩)]}
  let parent := newInstance added target box
  put parent handler {props := [(Proxy.getKey,⟨.data (.ref trapId) true,true,true⟩)]}

def cell (v : Int) : Obj := {props := [(logKey,⟨.data (.big v) true,true,true⟩)]}
def initial : Heap := put classHeap logCell (cell 0)

def log (h : Heap) : Option Int := do
  let some ⟨.data (.prim (.big n)) _,_,_⟩ := (h logCell).own logKey | none
  return n

def update (x : Int) (expr : Arithmetic) : Action Int := fun h => do
  let n ← log h
  let v := expr.eval (locals x n)
  return ⟨put h logCell (cell v),.ok v,[.define logCell logKey (.big v)]⟩

theorem updated (x : Int) (e : Arithmetic) (h : Heap) {n : Int} (read : log h = some n) :
    let v := e.eval (locals x n)
    update x e h = some ⟨put h logCell (cell v),.ok v,[.define logCell logKey (.big v)]⟩ ∧
    log (put h logCell (cell v)) = some v := by
  constructor
  · simp [update,read]
  · simp [log,cell,Obj.own,Val.big]

def again (host : Host) (pair : Resolver) (s : Promises.State) (rejecting : Bool) (n : Int) :
    Action Unit := do
  let fn := if rejecting then outerReject else outerResolve
  let arg := Val.big n
  emit (.call fn .undef [arg])
  reenter host pair s [if rejecting then .error (.thrown arg) else .ok arg]

theorem again_ignored (host : Host) {pair : Resolver} {s : Promises.State}
    (locked : s.cells pair.cell = some (pair.promise,true)) (rejecting : Bool) (n : Int) :
    again host pair s rejecting n =
      emit (.call (if rejecting then outerReject else outerResolve) .undef [.big n]) := by
  funext h
  simp [again,reenter_locked host locked,Bind.bind,bindAction,emit,ret]

def inherited (p : Program) (x : Int) (host : Host) (pair : Resolver) (s : Promises.State) :
    Hooks := fun fn self args => do
  if fn != getterId || !self.same (.ref (receiver p)) || !args.isEmpty then unsupported
  else
    let current ← update x p.getter
    again host pair s true (x-1)
    again host pair s false (x-2)
    match p.exit with
    | .thrown e => abrupt (.thrown (.big (e.eval (locals x current))))
    | .callback _ _ _ => return .ref callbackId

def trap (p : Program) (x : Int) (host : Host) (pair : Resolver) (s : Promises.State) :
    Hooks := fun fn self args => do
  let some write := p.proxy | unsupported
  let [.ref o,key,r] := args | unsupported
  if fn != trapId || !self.same (.ref handler) || o != target ||
      !key.same Promises.thenKey.value || !r.same (.ref wrapper) then unsupported
  else
    let _ ← update x write
    again host pair s true x
    ordinaryGet (inherited p x host pair s) 2 o Promises.thenKey r

def classGet (p : Program) (x : Int) (host : Host) : Lookup :=
  if p.proxy.isSome then
    through (.live target handler) fun pair s =>
      Proxy.ordinary (trap p x host pair s) (fun id => id == trapId) 2
  else
    fun pair s obj =>
      ordinaryGet (inherited p x host pair s) 2 obj Promises.thenKey (.ref obj)

end Model
end ECMA.Thenables
