import DecoratorPlan

/- Bigint-only wrapper bodies. Only extra initializers may modify log.
   The initial value and writes pass through every registered init/set
   operation. Decorated reads run the getter and then the method. -/
namespace ECMA.Decorators
open Objects
open AsyncFunctions (Arithmetic)

def xName : Ident := Source.letters "x"
def logName : Ident := Source.letters "log"
def vName : Ident := Source.letters "v"

def scope (x : Int) (name : Ident) (n : Int) :=
  Effect.put (Effect.put (fun _ => 0) xName x) name n

def transform (x : Int) (name : Ident) : Pipeline → Int → Int
  | [],v => v
  | d :: ds,v => transform x name ds (d.expr.eval (scope x name v))

def adjust (x : Int) : Pipeline → Int → Int
  | [],v => v
  | d :: ds,v => adjust x ds (v + d.expr.eval (scope x xName x))

def Plan.log (p : Plan) (x : Int) : Int :=
  let cls := transform x logName p.classExtra 0
  let method := transform x logName p.methodExtra cls
  transform x logName p.accessorExtra method

def Plan.initial (p : Plan) (x : Int) := transform x vName p.init x
def Plan.read (p : Plan) (x slot : Int) := adjust x p.method (adjust x p.get slot)
def Plan.assigned (p : Plan) (x : Int) := transform x vName p.set (p.read x (p.initial x))
def Plan.answer (p : Plan) (x : Int) := p.read x (p.assigned x) + p.log x

def PipelineClosed (ds : Pipeline) (names : List Ident) :=
  ds.all fun d => decide (d.expr.names ⊆ names)

def Plan.valid (p : Plan) : Prop :=
  PipelineClosed (p.classExtra ++ p.methodExtra ++ p.accessorExtra) [xName,logName] ∧
  PipelineClosed (p.init ++ p.set) [xName,vName] ∧ PipelineClosed (p.method ++ p.get) [xName]

instance (p : Plan) : Decidable p.valid := by unfold Plan.valid; infer_instance

def Calculates (ds : Pipeline) (names : List Ident) (s : Effect.Store) :=
  ∀ d ∈ ds, Effect.Evaluates names [] s d.expr.expr (.ok (.big (d.expr.eval s)))

theorem calculated {ds : Pipeline} {names : List Ident} (ok : PipelineClosed ds names)
    (s : Effect.Store) : Calculates ds names s := by
  intro d mem
  have hit := List.all_eq_true.mp ok d mem
  exact Effect.evaluate_sound (d.expr.agrees _ (of_decide_eq_true hit))

def Plan.CalculatesAll (p : Plan) (x : Int) : Prop :=
  (∀ log, Calculates (p.classExtra ++ p.methodExtra ++ p.accessorExtra)
    [xName,logName] (scope x logName log)) ∧
  (∀ v, Calculates (p.init ++ p.set) [xName,vName] (scope x vName v)) ∧
  Calculates (p.method ++ p.get) [xName] (scope x xName x)

theorem Plan.calculates {p : Plan} (valid : p.valid) (x : Int) : p.CalculatesAll x :=
  ⟨fun _ => calculated valid.1 _,fun _ => calculated valid.2.1 _,calculated valid.2.2 _⟩

namespace Model

def realm : ClassRealm := ⟨0,1⟩
def box : ClassRefs := ⟨2,3⟩
def instanceId : Ref := 4
def readId : Ref := 5
def getterId : Ref := 6
def setterId : Ref := 7
def slot : PrivateName := 0
def readKey : Key := .str [114,101,97,100]
def amountKey : Key := .str [97,109,111,117,110,116]

def linked : Heap := linkClass (fun _ => {}) realm box .base

def installed : Heap :=
  let proto := linked box.prototype
  put linked box.prototype {proto with props := proto.props ++ [
    (readKey,⟨.data (.ref readId) true,false,true⟩),
    (amountKey,⟨.accessor (some getterId) (some setterId),false,true⟩)]}

def empty : Heap := newInstance installed instanceId box

def filled (n : Int) : Heap :=
  put empty instanceId {empty instanceId with privates := [(slot,.field (.big n))]}

def changed (old n : Int) : Heap :=
  put (filled old) instanceId {empty instanceId with privates := [(slot,.field (.big n))]}

theorem first_slot (n : Int) : privateAdd instanceId slot (.field (.big n)) empty =
    some ⟨filled n,.ok (),[.privateAdd instanceId slot]⟩ := by rfl'

theorem final_slot (old n : Int) :
    privateFind (changed old n) instanceId slot = some (.field (.big n)) ∧
    (changed old n instanceId).own amountKey = none ∧
    (changed old n instanceId).proto = some box.prototype ∧
    (changed old n box.prototype).own amountKey =
      some ⟨.accessor (some getterId) (some setterId),false,true⟩ :=
  ⟨by rfl',by rfl',by rfl',by rfl'⟩

private def noneCalled : Hooks := fun _ _ _ => unsupported

def accessor (p : Plan) (x : Int) : Hooks := fun id self args => do
  if id == getterId then
    let .prim (.big value) ← privateGet noneCalled self slot | unsupported
    return .big (adjust x p.get value)
  if id == setterId then
    let [.prim (.big value)] := args | unsupported
    privateSet noneCalled self slot (.big (transform x vName p.set value))
    return .undef
  unsupported

def method (p : Plan) (x : Int) : Hooks := fun id self args => do
  if id != readId || !args.isEmpty then unsupported
  else
    let .ref obj := self | typeError
    let .prim (.big n) ← ordinaryGet (accessor p x) 2 obj amountKey self | unsupported
    return .big (adjust x p.method n)

def invoke (p : Plan) (x : Int) : Action Int := do
  let self := Val.ref instanceId
  let .ref f ← ordinaryGet noneCalled 2 instanceId readKey self | typeError
  let .prim (.big answer) ← call (method p x) f self [] | unsupported
  return answer

def assign (p : Plan) (x n : Int) : Action Unit :=
  requireSet (ordinarySet (accessor p x) 2 instanceId amountKey (.big n) (.ref instanceId))

def readEvents : List Objects.Event :=
  [.call readId (.ref instanceId) [],.call getterId (.ref instanceId) []]

def writeEvents (before after : Int) : List Objects.Event :=
  [.call setterId (.ref instanceId) [.big before],.privateSet instanceId slot (.big after)]

theorem read_initial (p : Plan) (x n : Int) :
    invoke p x (filled n) = some ⟨filled n,.ok (p.read x n),readEvents⟩ := by rfl'

theorem read_written (p : Plan) (x old n : Int) :
    invoke p x (changed old n) = some ⟨changed old n,.ok (p.read x n),readEvents⟩ := by rfl'

theorem write_through (p : Plan) (x old n : Int) :
    let value := transform x vName p.set n
    assign p x n (filled old) = some ⟨changed old value,.ok (),writeEvents n value⟩ := by rfl'

theorem missing_brand (p : Plan) (x n : Int) :
    ordinaryGet (accessor p x) 2 instanceId amountKey (.ref instanceId) empty =
      some ⟨empty,.error (.error .typeError),[.call getterId (.ref instanceId) []]⟩ ∧
    assign p x n empty = some ⟨empty,.error (.error .typeError),
      [.call setterId (.ref instanceId) [.big n]]⟩ := ⟨by rfl',by rfl'⟩

end Model
end ECMA.Decorators
