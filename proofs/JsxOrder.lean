import JsxRead

/- Evaluation order for the admitted pure JSX fragment. Each event
   records an evaluated attribute initializer or a call to h. The
   argument object is constructed before the children; child calls are
   evaluated left-to-right, then the parent factory is invoked. -/
namespace ECMA.JSX

inductive Step where
  | write (field : Field Int)
  | invoke (call : Call)
  deriving DecidableEq

def Step.called : Step → Option Call
  | .write _ => none
  | .invoke c => some c

mutual
  def Tree.events (props : Int → α → Writes) (x : Int) : Tree α → List Step
    | .expr _ | .text _ => []
    | .node tag a cs =>
      let ws := props x a
      (ws.getD []).map Step.write ++ cs.events props x ++
        [.invoke ⟨tag.string,ws,(cs.run props x).values⟩]
  def Forest.events (props : Int → α → Writes) (x : Int) : Forest α → List Step
    | .nil => []
    | .cons c cs => c.events props x ++ cs.events props x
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
        Forest.calls props x cs, Tree.run, Arguments.invoke]
      rfl
  theorem Forest.calls (props : Int → α → Writes) (x : Int) (ts : Forest α) :
      (ts.events props x).filterMap Step.called = (ts.run props x).calls := by
    cases ts with
    | nil => rfl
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
  theorem Forest.ordered (x : Int) (ts : Forest Attributes) :
      ts.events attributes x = ts.lowered.events properties x := by
    cases ts with
    | nil => rfl
    | cons c cs =>
      simp only [Forest.events, Forest.lowered, Tree.ordered x c, Forest.ordered x cs]
end

theorem File.order (f : File) (x : Int) :
    f.root.events attributes x = f.lowered.root.events properties x := f.root.ordered x

theorem Corresponds.order {ts js : List Nat} {f : File} (pair : Corresponds ts js f) (x : Int) :
    (readTS ts).map (fun source => source.root.events attributes x) =
    (readJS js).map (fun target => target.root.events properties x) := by
  simp [pair.1, pair.2, File.order]

end ECMA.JSX
