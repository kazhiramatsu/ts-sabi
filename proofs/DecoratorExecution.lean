import DecoratorCode

/- Event-level execution. The explicit operation steps describe the
   composed method and accessors. The object trace records calls at
   property boundaries and each individual initializer. Class extra
   initializers run before construction, method extras before the first
   instance field and accessor extras immediately after installing it. -/
namespace ECMA.Decorators
open Objects

namespace Model

-- Initializers use consecutive fresh identities after the method,
-- getter and setter. Extra initializers receive no arguments.
def extraEvent (id self : Ref) : Objects.Event := .call id (.ref self) []
def initEvent (id : Ref) (v : Int) : Objects.Event := .call id (.ref instanceId) [.big v]

def extras (x : Int) (self : Ref) : Pipeline → Ref → Int → Action Int
  | [],_,log => ret log
  | d :: ds,id,log => do
    emit (extraEvent id self)
    extras x self ds (id+1) (d.expr.eval (scope x logName log))

def extraEvents (self : Ref) : Pipeline → Ref → List Objects.Event
  | [],_ => []
  | _ :: ds,id => extraEvent id self :: extraEvents self ds (id+1)

def initSlot (x : Int) : Pipeline → Ref → Int → Action Int
  | [],_,v => ret v
  | d :: ds,id,v => do
    emit (initEvent id v)
    initSlot x ds (id+1) (d.expr.eval (scope x vName v))

def initEvents (x : Int) : Pipeline → Ref → Int → List Objects.Event
  | [],_,_ => []
  | d :: ds,id,v => initEvent id v :: initEvents x ds (id+1) (d.expr.eval (scope x vName v))

theorem extra_done (x : Int) (self : Ref) (ds : Pipeline) (id : Ref) (log : Int) (h : Heap) :
    extras x self ds id log h = some ⟨h,.ok (transform x logName ds log),extraEvents self ds id⟩ := by
  induction ds generalizing log id with
  | nil => rfl
  | cons d ds ih => simp [extras,transform,extraEvents,Bind.bind,bindAction,emit,ih]

theorem init_done (x : Int) (ds : Pipeline) (id : Ref) (v : Int) (h : Heap) :
    initSlot x ds id v h = some ⟨h,.ok (transform x vName ds v),initEvents x ds id v⟩ := by
  induction ds generalizing v id with
  | nil => rfl
  | cons d ds ih => simp [initSlot,transform,initEvents,Bind.bind,bindAction,emit,ih]

def allocate : Action Unit := fun h => some ⟨newInstance h instanceId box,.ok (),[]⟩

theorem allocated : allocate installed = some ⟨empty,.ok (),[]⟩ := rfl

end Model
open Model

def Plan.methodStart (p : Plan) := 8 + p.classExtra.length
def Plan.initStart (p : Plan) := p.methodStart + p.methodExtra.length
def Plan.extraStart (p : Plan) := p.initStart + p.init.length

def Plan.perform (p : Plan) (x : Int) : Action Val := do
  let cls ← extras x box.ctor p.classExtra 8 0
  allocate
  let log ← extras x instanceId p.methodExtra p.methodStart cls
  let value ← initSlot x p.init p.initStart x
  privateAdd instanceId slot (.field (.big value))
  let log ← extras x instanceId p.accessorExtra p.extraStart log
  let first ← Model.invoke p x
  assign p x first
  let result ← Model.invoke p x
  return .big (result + log)

def Plan.trace (p : Plan) (x : Int) :=
  extraEvents box.ctor p.classExtra 8 ++
  extraEvents instanceId p.methodExtra p.methodStart ++
  initEvents x p.init p.initStart x ++ [.privateAdd instanceId slot] ++
  extraEvents instanceId p.accessorExtra p.extraStart ++
  readEvents ++ writeEvents (p.read x (p.initial x)) (p.assigned x) ++ readEvents

def Plan.heap (p : Plan) (x : Int) := changed (p.initial x) (p.assigned x)

theorem Plan.performed (p : Plan) (x : Int) :
    p.perform x installed = some ⟨p.heap x,.ok (.big (p.answer x)),p.trace x⟩ := by
  simp [perform,trace,heap,answer,log,assigned,initial,Bind.bind,bindAction,extra_done,allocated,
    init_done,first_slot,read_initial,write_through,read_written,pure,ret]

def Program.run (p : Program) (x : Int) : Option (Finish Val) := do
  let plan ← p.build
  plan.perform x installed

theorem Program.executed (p : Program) (x : Int) :
    p.run x = some ⟨p.plan.heap x,.ok (.big (p.plan.answer x)),p.plan.trace x⟩ := by
  simp [run,built,Plan.performed]

end ECMA.Decorators
