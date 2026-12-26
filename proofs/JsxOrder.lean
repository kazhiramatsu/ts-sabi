import JsxRead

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

theorem File.order (f : File) (x : Int) :
    f.root.events attributes x = f.lowered.root.events properties x := by
  rw [f.root_lowered]
  exact f.root.ordered x

theorem Corresponds.order {ts js : List Nat} {f : File} (pair : Corresponds ts js f) (x : Int) :
    (readTS ts).map (fun source => source.root.events attributes x) =
    (readJS js).map (fun target => target.root.events properties x) := by
  simp [pair.1, pair.2, File.order]

end ECMA.JSX
