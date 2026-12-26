import Decorator
import AsyncRead

/- Named, closed decorator bodies. A pipeline denotes a callable built
   by nesting wrappers, with each operation tagged by its declaration.
   Additive method/getter wrappers call the previous implementation first.
   Setter wrappers transform their argument before forwarding it. Auto-
   accessor init functions are prepended, unlike extra initializers. -/
namespace ECMA.Decorators
open Objects
open AsyncFunctions (Arithmetic)

structure Step where
  name : Ident
  expr : Arithmetic
  deriving DecidableEq

structure Method where
  write : Step
  delta : Arithmetic
  deriving DecidableEq

structure Accessor where
  write : Step
  init : Arithmetic
  read : Arithmetic
  assign : Arithmetic
  deriving DecidableEq

def Method.adjust (m : Method) : Step := ⟨m.write.name,m.delta⟩
def Accessor.start (a : Accessor) : Step := ⟨a.write.name,a.init⟩
def Accessor.get (a : Accessor) : Step := ⟨a.write.name,a.read⟩
def Accessor.set (a : Accessor) : Step := ⟨a.write.name,a.assign⟩

abbrev Pipeline := List Step

structure Program where
  classes : List Step
  methods : List Method
  accessors : List Accessor
  deriving DecidableEq

structure Plan where
  classExtra : Pipeline
  methodExtra : Pipeline
  accessorExtra : Pipeline
  method : Pipeline
  get : Pipeline
  set : Pipeline
  init : Pipeline
  calls : List Ident
  deriving DecidableEq

def classSite : Site := {name := Source.letters "Box"}
def methodSite : Site := {name := Source.letters "read"}
def accessorSite : Site := {name := Source.letters "amount"}

def classBody : Host Pipeline Step := fun d _ _ =>
  .add (some [d]) (.finish .preserve)

def methodBody : Host Pipeline Method := fun d target _ =>
  match target with
  | .method old =>
    .add (some [d.write]) (.finish (.replace (old ++ [d.adjust])))
  | _ => .raise (.error .typeError)

def accessorBody : Host Pipeline Accessor := fun d target _ =>
  match target with
  | .accessor get set =>
    .add (some [d.write]) (.finish (.accessor (some (get ++ [d.get]))
      (some (d.set :: set)) (some [d.start])))
  | _ => .raise (.error .typeError)

theorem class_layers (ds : List Step) :
    decorate classBody classSite (.classDecl []) ds = .ok {
      target := .classDecl []
      extra := ds.reverse.map (fun d => [d])
      calls := ds.reverse } := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [decorate,ih,List.reverse_cons,List.map_append]
    rfl

theorem method_layers (ds : List Method) :
    decorate methodBody methodSite (.method []) ds = .ok {
      target := .method (ds.reverse.map Method.adjust)
      extra := ds.reverse.map (fun d => [d.write])
      calls := ds.reverse } := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [decorate,ih,List.reverse_cons,List.map_append,List.map_append]
    rfl

theorem accessor_layers (ds : List Accessor) :
    decorate accessorBody accessorSite (.accessor [] []) ds = .ok {
      target := .accessor (ds.reverse.map Accessor.get) (ds.map Accessor.set)
      initial := ds.map (fun d => [d.start])
      extra := ds.reverse.map (fun d => [d.write])
      calls := ds.reverse } := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [decorate,ih,List.reverse_cons,List.map_append,List.map_append]
    rfl

-- The source grammar supplies a public instance method followed by a
-- public auto-accessor. The class decorators are applied last.
def Program.build (p : Program) : Option Plan := do
  let m ← (decorate methodBody methodSite (.method []) p.methods).toOption
  let a ← (decorate accessorBody accessorSite (.accessor [] []) p.accessors).toOption
  let c ← (decorate classBody classSite (.classDecl []) p.classes).toOption
  let .method f := m.target | none
  let .accessor get set := a.target | none
  let .classDecl [] := c.target | none
  let calls := (m.calls.map fun d => d.write.name) ++ (a.calls.map fun d => d.write.name) ++
    c.calls.map Step.name
  return ⟨c.extra.flatten,m.extra.flatten,a.extra.flatten,f,get,set,a.initial.flatten,calls⟩

def Program.plan (p : Program) : Plan := {
  classExtra := p.classes.reverse
  methodExtra := p.methods.reverse.map Method.write
  accessorExtra := p.accessors.reverse.map Accessor.write
  method := p.methods.reverse.map Method.adjust
  get := p.accessors.reverse.map Accessor.get
  set := p.accessors.map Accessor.set
  init := p.accessors.map Accessor.start
  calls := (p.methods.reverse.map fun d => d.write.name) ++
    (p.accessors.reverse.map fun d => d.write.name) ++ p.classes.reverse.map Step.name }

private theorem singletons (f : α → Step) (xs : List α) :
    (xs.map (fun x => [f x])).flatten = xs.map f := by
  induction xs <;> simp_all

theorem Program.built (p : Program) : p.build = some p.plan := by
  have one : (p.classes.reverse.map fun d => [d]).flatten = p.classes.reverse := by
    simpa using singletons id p.classes.reverse
  simp only [build,method_layers,accessor_layers,class_layers,Except.toOption,
    Option.bind_eq_bind,Option.bind_some,one,singletons,plan]
  rfl

end ECMA.Decorators
