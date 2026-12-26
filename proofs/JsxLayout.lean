import JsxCore

/- Evaluation order for the admitted pure JSX fragment. Each event
   records an attribute initializer, a component, or a call to h. The
   argument object is constructed before the children. Child calls are
   evaluated left-to-right, then the parent factory is invoked. -/
namespace ECMA.JSX

inductive Step where
  | write (field : Field Int)
  | component (fn : Component) (input output : Int)
  | invoke (call : Call)
  deriving DecidableEq

def Step.called : Step → Option Call
  | .write _ | .component .. => none
  | .invoke c => some c

def Call.events (c : Call) : List Step :=
  match c.tag.target with
  | .component f | .member f => [.component f c.total (f.invoke c.total), .invoke c]
  | _ => [.invoke c]

theorem Call.called (c : Call) : c.events.filterMap Step.called = [c] := by
  unfold events
  split <;> rfl

mutual
  def Tree.events (props : Int → α → Writes) (x : Int) : Tree α → List Step
    | .expr _ | .text _ => []
    | .node tag a cs =>
      let ws := props x a
      (ws.getD []).map Step.write ++ cs.events props x ++
        (Call.mk tag ws (cs.run props x).values).events
    | .nested tag attr cs =>
      let slot := Field.value (attr.run props x).value.number
      attr.events props x ++ [.write slot] ++ cs.events props x ++
        (Call.mk tag (some [slot]) (cs.run props x).values).events
  def Forest.events (props : Int → α → Writes) (x : Int) : Forest α → List Step
    | .nil => []
    | .cons c cs => c.events props x ++ cs.events props x
    | .spread ds cs => ds.events props x ++ cs.events props x
end

private theorem skipped (fs : List (Field Int)) :
    (fs.map Step.write).filterMap Step.called = [] := by
  simp [Step.called]

mutual
  theorem Tree.calls (props : Int → α → Writes) (x : Int) (t : Tree α) :
      (t.events props x).filterMap Step.called = (t.run props x).calls := by
    cases t with
    | expr | text => rfl
    | node tag a cs =>
      simp only [Tree.events, List.filterMap_append, skipped, List.nil_append,
        Forest.calls props x cs, Tree.run, Arguments.invoke, Call.called]
    | nested tag attr cs =>
      simp only [Tree.events, List.filterMap_append, Tree.run, Evaluation.asProp, Arguments.invoke,
        Tree.calls props x attr, Forest.calls props x cs, Call.called]
      simp [Step.called]
  theorem Forest.calls (props : Int → α → Writes) (x : Int) (ts : Forest α) :
      (ts.events props x).filterMap Step.called = (ts.run props x).calls := by
    cases ts with
    | nil => rfl
    | spread ds cs =>
      simp only [Forest.events, List.filterMap_append, Forest.calls props x ds,
        Forest.calls props x cs, Forest.run, Arguments.append]
    | cons c cs =>
      simp only [Forest.events, List.filterMap_append, Tree.calls props x c,
        Forest.calls props x cs, Forest.run]
end

mutual
  theorem Tree.ordered (x : Int) (t : Tree Attributes) :
      t.events attributes x = t.lowered.events properties x := by
    cases t with
    | expr | text => rfl
    | node tag a cs =>
      simp only [Tree.events, Tree.lowered, attributes_lower, Forest.ordered x cs,
        Forest.preserves x cs]
    | nested tag attr cs =>
      simp only [Tree.events, Tree.lowered, Tree.ordered x attr, Tree.preserves x attr,
        Forest.ordered x cs, Forest.preserves x cs]
  theorem Forest.ordered (x : Int) (ts : Forest Attributes) :
      ts.events attributes x = ts.lowered.events properties x := by
    cases ts with
    | nil => rfl
    | spread ds cs =>
      simp only [Forest.events, Forest.lowered, Forest.ordered x ds, Forest.ordered x cs]
    | cons c cs =>
      simp only [Forest.events, Forest.lowered, Tree.ordered x c, Forest.ordered x cs]
end

def Tag.bound (decls : List Component) (t : Tag) : Bool :=
  match t.target with
  | .component c | .member c => t.factory.dispatch && decide (c ∈ decls)
  | _ => true

mutual
  def Tree.bound (decls : List Component) : Tree α → Bool
    | .expr _ | .text _ => true
    | .node tag _ cs => tag.bound decls && cs.bound decls
    | .nested tag expr cs => tag.bound decls && expr.bound decls && cs.bound decls
  def Forest.bound (decls : List Component) : Forest α → Bool
    | .nil => true
    | .cons c cs => c.bound decls && cs.bound decls
    | .spread ds cs => ds.bound decls && cs.bound decls
end

/- A JSX-valued component binds its input slot to the factory's fresh
   argument object. The private arithmetic language reads props.value
   from the value slot. A rendering tree instead uses the input slot. -/
def exchange : Formula → Formula
  | .value => .input
  | .input => .value
  | .lit n => .lit n
  | .add a b => .add (exchange a) (exchange b)
  | .sub a b => .sub (exchange a) (exchange b)
  | .scale n e => .scale n (exchange e)

theorem exchange_eval (e : Formula) (a b : Int) :
    (exchange e).eval a b = e.eval b a := by
  induction e <;> simp_all [exchange, Objects.Locals.Expr.eval]

def Tree.element : Tree α → Bool
  | .node .. | .nested .. => true
  | _ => false

theorem Tree.element_value (t : Tree α) (props : Int → α → Writes)
    (x : Int) (ok : t.element = true) :
    (t.run props x).value = .big (t.run props x).value.number := by
  cases t <;> first | rfl | contradiction

structure Layout (α : Type) where
  fn : Component
  root : Tree α
  deriving DecidableEq

def Layout.lowered (b : Layout Attributes) : Layout Argument := ⟨b.fn,b.root.lowered⟩

-- Bodies are stored in reverse declaration order. Every JSX body may
-- reference only previously declared components. No call-depth bound
-- and no assumption of termination of recursive components is needed.
def earlier (scope : List Component) (fn : Component) :=
  scope.takeWhile fun f => f != fn

def Layout.checked (scope : List Component) (b : Layout Attributes) :=
  decide (b.fn ∈ scope) && b.root.element && b.root.bound (earlier scope b.fn) &&
    decide (b.fn.body = exchange b.root.lowered.formula)

def wellScoped : List Component → List (Layout Attributes) → Bool
  | _, [] => true
  | scope, b :: bs => b.checked scope && wellScoped (earlier scope b.fn) bs

theorem Layout.exact {scope : List Component} {b : Layout Attributes} (ok : b.checked scope = true)
    (x : Int) : (b.root.run attributes x).value = .big (b.fn.invoke x) ∧
      (b.lowered.root.run properties x).value = .big (b.fn.invoke x) := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,element⟩,_⟩,formula⟩ := ok
  have result : (b.root.run attributes x).value = .big (b.fn.invoke x) := by
    rw [b.root.element_value attributes x element, b.root.preserves x, Component.invoke, formula,
      exchange_eval, Tree.exact]
  exact ⟨result, by rw [b.root.preserves x] at result; exact result⟩

theorem wellScoped_member {ds : List (Layout Attributes)} {scope : List Component}
    {b : Layout Attributes} (ok : wellScoped scope ds = true) (mem : b ∈ ds) :
    ∃ deps, deps ⊆ scope ∧ b.checked deps = true := by
  induction ds generalizing scope with
  | nil => contradiction
  | cons d ds ih =>
    simp only [wellScoped, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with eq | rest
    · subst d
      exact ⟨scope, List.Subset.refl _, ok.1⟩
    obtain ⟨deps,sub,checked⟩ := ih ok.2 rest
    exact ⟨deps, List.Subset.trans sub (List.takeWhile_sublist _).subset, checked⟩

-- A component-completion event follows every action in its body. Insert
-- that body's actions before the event, at the exact subtotal supplied
-- by h. Later passes visit the earlier declarations used in the body.
def Layout.inlineAt (props : Int → α → Writes) (b : Layout α) : Step → List Step
  | .component fn arg out =>
    let here := Step.component fn arg out
    if fn = b.fn then b.root.events props arg ++ [here] else [here]
  | e => [e]

def expand (props : Int → α → Writes) : List (Layout α) → List Step → List Step
  | [], events => events
  | b :: bs, events => expand props bs (events.flatMap (b.inlineAt props))

theorem expand_append (props : Int → α → Writes) (ds : List (Layout α)) (a b : List Step) :
    expand props ds (a ++ b) = expand props ds a ++ expand props ds b := by
  induction ds generalizing a b with
  | nil => rfl
  | cons d ds ih => rw [expand, List.flatMap_append, ih]; rfl

theorem expand_component (props : Int → α → Writes) (d : Layout α) (ds : List (Layout α))
    (arg : Int) :
    expand props (d :: ds) [.component d.fn arg (d.fn.invoke arg)] =
      expand props ds (d.root.events props arg) ++
      expand props ds [.component d.fn arg (d.fn.invoke arg)] := by
  simp [expand, Layout.inlineAt, expand_append]

theorem Layout.ordered (b : Layout Attributes) :
    b.inlineAt attributes = b.lowered.inlineAt properties := by
  funext e
  cases e with
  | component fn arg result =>
    by_cases eq : fn = b.fn <;> simp [inlineAt, lowered, eq, Tree.ordered]
  | _ => rfl

theorem expand_ordered (ds : List (Layout Attributes)) (events : List Step) :
    expand attributes ds events = expand properties (ds.map Layout.lowered) events := by
  induction ds generalizing events with
  | nil => rfl
  | cons b bs ih => rw [expand, List.map_cons, expand, b.ordered, ih]

end ECMA.JSX
