import ClosureConstruct
import AsyncRead

/- Closed constructor examples. Object and function prototypes, the
   constructor, its bound wrapper, the ignored receiver, the getter,
   the argument list and the fresh instance all have different addresses.
   A private heap cell holds the lexical getter counter. It cannot be
   accessed through any of the user-visible objects. -/
namespace ECMA.Closures.Construct
open Objects
open AsyncFunctions (Arithmetic)

inductive Site where
  | ordinary (arg : Arithmetic)
  | bound
  | alternate (arg : Arithmetic)
  deriving DecidableEq

structure Builder where
  direct : Arithmetic
  alternate : Arithmetic
  fixed : Arithmetic
  site : Site
  deriving DecidableEq

inductive Program where
  | build (b : Builder)
  | arrow
  | arrowTarget
  deriving DecidableEq

namespace Model

def realm : ClassRealm := ⟨8,9⟩
def key : Key := .str [118,97,108,117,101] -- value
def box := 1
def bound := 2
def array := 3
def ignored := 4
def counter := 5
def getter := 6
def fresh := 7
def proto := 10
def arrayPrototype := 11

def cell (n : Int) : Obj := {props := [(key,Dense.data (.big n))]}

def base : Heap := put (put (fun _ => {}) counter (cell 0)) ignored
  {cell 0 with proto := some realm.objectPrototype}

def silent : Hooks := fun _ _ _ => unsupported

def load (p : Ref) : Action Int := do
  let .prim (.big n) ← ordinaryGet silent 1 p key (.ref p) | unsupported
  ret n

def store (p : Ref) (v : Int) : Action Unit :=
  requireSet (ordinarySet silent 3 p key (.big v) (.ref p))

def hooks : Hooks := fun id receiver args => do
  if id != getter || !args.isEmpty then unsupported else
  let n ← load counter
  store counter (n+1)
  if receiver.same (.ref bound) then
    ordinaryGet silent 1 box prototypeKey (.ref box)
  else if receiver.same (.ref array) then
    ret (.prim (.num (.fromBig 1)))
  else unsupported

def dispatch := Proxy.ordinary hooks (· == getter) 3
def xName : Ident := [120]
def vName : Ident := [118]
def capture (x : Int) : Context := ({} : Context).declare xName true (.big x)

def scope (x : Int) : Effect.Store := Effect.put (fun _ => 0) xName x
def frame (x v : Int) := Effect.put (scope x) vName v

-- The constructor body observes the final newTarget and the this
-- binding created at entry. It reads x from the captured lexical scope
-- and v from the parameter binding, then writes this.value.
def execute (x : Int) (p : Plan Builder) (instanceRef : Ref) : Action Val := do
  let ctx := p.enter instanceRef (capture x).store
  let .ref receiver := ctx.scope.thisValue | unsupported
  let .ok (.prim (.big outer)) := ctx.store.read ctx.scope xName | unsupported
  let .ok (.prim (.big arg)) := ctx.store.read ctx.scope vName | unsupported
  let formula := if p.newTarget = box then p.target.body.direct else p.target.body.alternate
  store receiver (formula.eval (frame outer arg))
  ret .undef

def host (x : Int) : Host Builder := ⟨realm,dispatch,execute x⟩

def fn (b : Builder) (x : Int) : Ordinary Builder :=
  ⟨box,.strict,(capture x).scope,[vName],b⟩

def fixed (b : Builder) (x : Int) : List Val := [.big (b.fixed.eval (scope x))]

def functions (b : Builder) (x : Int) : Registry Builder :=
  let initial : Registry Builder := {}
  let table := initial.define (capture x).scope .strict [vName] b
  table.bind (.direct (fn b x)) (.ref ignored) (fixed b x)

def args (x : Int) : Site → List Val
  | .ordinary arg | .alternate arg => [.big (arg.eval (scope x))]
  | .bound => []

def target : Site → Val
  | .bound => .ref bound
  | _ => .ref box

def explicit : Site → Option Val
  | .alternate _ => some (.ref bound)
  | _ => none

def heap (b : Builder) (x : Int) : Heap :=
  let h := makeConstructor realm box proto base
  let withBound := put h bound {
    proto := some realm.functionPrototype
    props := [(prototypeKey,⟨.accessor (some getter) none,false,false⟩)] }
  put withBound array (Dense.arrayObject (some arrayPrototype) (args x b.site))

def construct (b : Builder) (x : Int) :=
  reflect (functions b x) (host x) fresh (target b.site) (.ref array) (explicit b.site)

def observe (item : Ref) : Action Val := do
  let n ← load item
  let hits ← load counter
  ret (.big (n+hits))

def invoke (b : Builder) (x : Int) := (construct b x >>= observe) (heap b x)

def raw (x : Int) (b : Builder) : Int :=
  match b.site with
  | .ordinary arg => b.direct.eval (frame x (arg.eval (scope x)))
  | .bound => b.direct.eval (frame x (b.fixed.eval (scope x)))
  | .alternate arg => b.alternate.eval (frame x (arg.eval (scope x)))

def hits : Site → Int
  | .alternate _ => 1
  | _ => 0

def enteredArgs (b : Builder) (x : Int) :=
  if b.site = .bound then fixed b x else args x b.site

def events (b : Builder) (x : Int) : List Objects.Event :=
  let earlier := match b.site with
    | .alternate _ => [.call getter (.ref bound) [],.define counter key (.big 1)]
    | _ => []
  earlier ++ [.call box (.ref fresh) (enteredArgs b x),.define fresh key (.big (raw x b))]

-- Two rejected Reflect.construct calls have an observable length
-- getter. Their catch clause returns x + hits. The arrow's expression
-- is unreachable, so execution of that body is deliberately excluded.
def arrowFunctions (x : Int) : Registry Unit :=
  let first := ({} : Registry Unit).define .module .strict [] ()
  first.define (capture x).scope .arrow [vName] ()

def arrowHeap (x : Int) : Heap := put (makeConstructor realm box proto base) array {
  proto := some realm.objectPrototype
  props := [(Dense.lengthKey,⟨.accessor (some getter) none,true,true⟩),
    (.index 0,Dense.data (.big x))] }

def arrowHost : Host Unit := ⟨realm,dispatch,fun _ _ => unsupported⟩

def attempt (x : Int) (asNewTarget : Bool) :=
  let arrow := Val.ref bound
  if asNewTarget then reflect (arrowFunctions x) arrowHost fresh (.ref box) (.ref array) (some arrow)
  else reflect (arrowFunctions x) arrowHost fresh arrow (.ref array) none

def catchArrow (x : Int) (asNewTarget : Bool) : Option (Finish Val) := do
  let first ← attempt x asNewTarget (arrowHeap x)
  match first.result with
  | .ok _ => return ⟨first.heap,.ok (.big 0),first.events⟩
  | .error _ =>
    let out ← (do
      let n ← load counter
      ret (.big (x + n)) : Action Val) first.heap
    return {out with events := first.events ++ out.events}

end Model

def Program.run (x : Int) : Program → Option (Finish Val)
  | .build b => Model.invoke b x
  | .arrow => Model.catchArrow x false
  | .arrowTarget => Model.catchArrow x true

def Program.answer (x : Int) : Program → Int
  | .build b => Model.raw x b + Model.hits b.site
  | .arrow | .arrowTarget => x

def Program.trace (x : Int) : Program → List Objects.Event
  | .build b => Model.events b x
  | .arrow | .arrowTarget => []

end ECMA.Closures.Construct
