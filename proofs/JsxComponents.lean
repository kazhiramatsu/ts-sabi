import JsxOrder

/- Each dispatch event records the actual function selected by the JSX
   tag, the bigint subtotal supplied in a fresh { value } object, and
   the returned bigint. Intrinsic tags produce no component call. -/
namespace ECMA.JSX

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

def Step.issued (decls : List Component) : Step → Prop
  | .component f x result => f ∈ decls ∧ result = f.invoke x
  | _ => True

def Issued (decls : List Component) (events : List Step) : Prop :=
  ∀ event ∈ events, event.issued decls

private theorem writesIssued (decls : List Component) (ws : List (Field Int)) :
    Issued decls (ws.map Step.write) := by
  intro e mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  trivial

private theorem Issued.append {ds : List Component} {a b : List Step}
    (left : Issued ds a) (right : Issued ds b) : Issued ds (a ++ b) := by
  intro e mem
  exact (List.mem_append.mp mem).elim (left e) (right e)

theorem Call.issued {ds : List Component} (c : Call) (ok : c.tag.bound ds = true) :
    Issued ds c.events := by
  cases eq : c.tag.target with
  | intrinsic | fragment => simp [Issued, events, eq, Step.issued]
  | component f | member f =>
    have mem : f ∈ ds := by
      simp only [Tag.bound, eq, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ok.2
    simp [Issued, events, eq, Step.issued, mem]

mutual
  theorem Tree.issued (props : Int → α → Writes) (x : Int) (t : Tree α)
      {ds : List Component} (ok : t.bound ds = true) : Issued ds (t.events props x) := by
    cases t with
    | expr | text => simp [Tree.events, Issued]
    | node tag a cs =>
      simp only [Tree.bound, Bool.and_eq_true] at ok
      obtain ⟨tagOk,csOk⟩ := ok
      exact ((writesIssued ds ((props x a).getD [])).append (Forest.issued props x cs csOk)).append
        (Call.issued ⟨tag,props x a,(cs.run props x).values⟩ tagOk)
    | nested tag attr cs =>
      simp only [Tree.bound, Bool.and_eq_true] at ok
      obtain ⟨⟨tagOk,attrOk⟩,csOk⟩ := ok
      let field := Field.value (attr.run props x).value.number
      have ws : Issued ds [.write field] := writesIssued ds [field]
      exact (((Tree.issued props x attr attrOk).append ws).append
        (Forest.issued props x cs csOk)).append
        (Call.issued ⟨tag,some [field],(cs.run props x).values⟩ tagOk)
  theorem Forest.issued (props : Int → α → Writes) (x : Int) (ts : Forest α)
      {ds : List Component} (ok : ts.bound ds = true) : Issued ds (ts.events props x) := by
    cases ts with
    | nil => simp [Forest.events, Issued]
    | cons c cs =>
      simp only [Forest.bound, Bool.and_eq_true] at ok
      exact (Tree.issued props x c ok.1).append (Forest.issued props x cs ok.2)
    | spread args cs =>
      simp only [Forest.bound, Bool.and_eq_true] at ok
      exact (Forest.issued props x args ok.1).append (Forest.issued props x cs ok.2)
end

end ECMA.JSX
