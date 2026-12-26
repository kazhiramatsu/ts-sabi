import JsxLayout

namespace ECMA.JSX

structure Render (α : Type) where
  name : Ident
  input : Ident
  components : List Component
  members : List Ident
  tag : Tag
  props : α
  nested : Option (Tree α)
  children : Forest α
  clauses : List Objects.Locals.Clause
  layouts : List (Layout α)
  deriving DecidableEq

abbrev File := Render Attributes
abbrev Emitted := Render Argument
abbrev Observation := Objects.Locals.Observation

def Render.root (p : Render α) : Tree α :=
  match p.nested with
  | none => .node p.tag p.props p.children
  | some v => .nested p.tag v p.children

def File.lowered (f : File) : Emitted :=
  ⟨f.name, f.input, f.components, f.members, f.tag, lower f.props, f.nested.map Tree.lowered,
    f.children.lowered, f.clauses, f.layouts.map Layout.lowered⟩

theorem File.root_lowered (f : File) : f.lowered.root = f.root.lowered := by
  simp only [lowered, Render.root]
  cases f.nested <;> rfl

def Render.events (props : Int → α → Writes) (p : Render α) (x : Int) :=
  expand props p.layouts (p.root.events props x)

def Render.evaluate (props : Int → α → Writes) (p : Render α) (x : Int) : Evaluation :=
  ⟨(p.root.run props x).value, (p.events props x).filterMap Step.called⟩

def Render.componentEvents (props : Int → α → Writes) (p : Render α) (fn : Component) (x : Int) :=
  expand props p.layouts [.component fn x (fn.invoke x)]

def Render.direct (props : Int → α → Writes) (p : Render α) (fn : Component) (x : Int) :
    Evaluation := ⟨.big (fn.invoke x), (p.componentEvents props fn x).filterMap Step.called⟩

def File.execute (f : File) (x : Int) := f.evaluate attributes x
def Emitted.execute (f : Emitted) (x : Int) := f.evaluate properties x

theorem File.order (f : File) (x : Int) :
    f.events attributes x = f.lowered.events properties x := by
  rw [Render.events, Render.events, f.root_lowered, f.root.ordered x, expand_ordered]
  rfl

theorem File.direct_compile (f : File) (fn : Component) (x : Int) :
    Render.direct attributes f fn x = Render.direct properties f.lowered fn x := by
  unfold Render.direct Render.componentEvents
  rw [expand_ordered]
  rfl

theorem File.compile (f : File) (x : Int) :
    f.execute x = f.lowered.execute x := by
  unfold File.execute Emitted.execute Render.evaluate
  rw [f.order, f.root_lowered, f.root.preserves]

def File.decision (f : File) : Objects.Locals.File :=
  ⟨f.name, some f.input, .ordinary (.literal none f.lowered.root.formula), f.clauses⟩

def File.observe (f : File) (x : Int) := f.decision.observe x
def File.holds (f : File) (o : Observation) := f.clauses.all (Objects.Locals.Clause.eval o)
def File.counterexample (f : File) := f.decision.counterexample
def File.verify (f : File) := f.decision.verify

theorem File.executed (f : File) (x : Int) :
    (f.execute x).value = .big (f.observe x).result := by
  rw [f.compile]
  change (f.lowered.root.run properties x).value = .big (f.lowered.root.formula.eval x 0)
  rw [Tree.exact]
  unfold Render.root
  cases f.lowered.nested <;> rfl

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ x, f.holds (f.observe x) = true := f.decision.verify_iff

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.observe o.input ∧ f.holds o = false :=
  Objects.Locals.File.counterexample_correct hit

end ECMA.JSX
