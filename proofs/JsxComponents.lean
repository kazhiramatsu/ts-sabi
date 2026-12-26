import JsxOrder

/- Each dispatch event records the actual function selected by the JSX
   tag, the bigint subtotal supplied in a fresh { value } object, and
   the returned bigint. Intrinsic tags produce no component call. -/
namespace ECMA.JSX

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

theorem Issued.weaken {a b : List Component} {events : List Step}
    (ok : Issued a events) (sub : a ⊆ b) : Issued b events := by
  intro e mem
  cases e with
  | component fn x result =>
    have both : fn ∈ a ∧ result = fn.invoke x := ok _ mem
    exact ⟨sub both.1,both.2⟩
  | _ => trivial

private theorem Layout.inline_issued {b : Layout Attributes} {scope decls : List Component}
    (checked : b.checked scope = true) (sub : scope ⊆ decls) {e : Step} (ok : e.issued decls) :
    Issued decls (b.inlineAt attributes e) := by
  have one : Issued decls [e] := by
    intro event mem
    rw [List.mem_singleton.mp mem]
    exact ok
  cases e with
  | component fn arg result =>
    simp only [inlineAt]
    split
    · simp only [Layout.checked, Bool.and_eq_true] at checked
      have events := b.root.issued attributes arg checked.1.2
      exact (events.weaken (List.Subset.trans (List.takeWhile_sublist _).subset sub)).append one
    exact one
  | _ => exact one

theorem Issued.expand {scope decls : List Component} {ds : List (Layout Attributes)}
    {events : List Step} (ok : Issued decls events) (sub : scope ⊆ decls)
    (checked : wellScoped scope ds = true) : Issued decls (JSX.expand attributes ds events) := by
  induction ds generalizing scope events with
  | nil => exact ok
  | cons b bs ih =>
    simp only [wellScoped, Bool.and_eq_true] at checked
    apply ih _ (List.Subset.trans (List.takeWhile_sublist _).subset sub) checked.2
    intro e mem
    obtain ⟨event,orig,inserted⟩ := List.mem_flatMap.mp mem
    exact Layout.inline_issued checked.1 sub (ok _ orig) _ inserted

theorem File.issued (f : File) (x : Int) (checked : wellScoped f.components f.layouts = true)
    (bound : f.root.bound f.components = true) : Issued f.components (f.events attributes x) :=
  (f.root.issued attributes x bound).expand (List.Subset.refl _) checked

private theorem notEarlier (scope : List Component) (fn : Component) :
    fn ∉ earlier scope fn := by
  unfold earlier
  induction scope with
  | nil => simp
  | cons f fs ih =>
    by_cases eq : f = fn
    · simp [eq]
    simp [eq,Ne.symm eq,ih]

private theorem Layout.no_calls {scope : List Component} {events : List Step}
    {d : Layout Attributes} (issued : Issued scope events) (absent : d.fn ∉ scope) :
    events.flatMap (d.inlineAt attributes) = events := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    have event := issued e List.mem_cons_self
    have tail : Issued scope rest := fun a mem => issued a (List.mem_cons_of_mem _ mem)
    have same : d.inlineAt attributes e = [e] := by
      cases e with
      | component fn arg out =>
        have inScope : fn ∈ scope := (show fn ∈ scope ∧ _ from event).1
        have ne : fn ≠ d.fn := fun h => absent (h ▸ inScope)
        simp [inlineAt, ne]
      | _ => rfl
    rw [List.flatMap_cons, same, ih tail]
    rfl

private theorem expand_unknown {scope : List Component} {ds : List (Layout Attributes)}
    (ok : wellScoped scope ds = true) {fn : Component} (out : fn ∉ scope) (x : Int) :
    expand attributes ds [.component fn x (fn.invoke x)] = [.component fn x (fn.invoke x)] := by
  induction ds generalizing scope with
  | nil => rfl
  | cons b bs ih =>
    simp only [wellScoped, Bool.and_eq_true] at ok
    have mem := ok.1
    simp only [Layout.checked, Bool.and_eq_true, decide_eq_true_eq] at mem
    have ne : fn ≠ b.fn := fun h => out (h.symm ▸ mem.1.1.1)
    have earlierOut : fn ∉ earlier scope b.fn := fun h => out ((List.takeWhile_sublist _).subset h)
    simp [expand, Layout.inlineAt, ne, ih ok.2 earlierOut]

-- Even a call from far down the declaration list expands exactly once.
-- Its own completion follows the complete trace of its body, including
-- the earlier private components that the body itself calls.
theorem expand_body {scope : List Component} {ds : List (Layout Attributes)}
    {b : Layout Attributes} (ok : wellScoped scope ds = true) (mem : b ∈ ds) (x : Int) :
    expand attributes ds [.component b.fn x (b.fn.invoke x)] =
      expand attributes ds (b.root.events attributes x) ++ [.component b.fn x (b.fn.invoke x)] := by
  induction ds generalizing scope with
  | nil => contradiction
  | cons d ds ih =>
    simp only [wellScoped, Bool.and_eq_true] at ok
    have absent := notEarlier scope d.fn
    rcases List.mem_cons.mp mem with same | listed
    · subst d
      have ready := ok.1
      simp only [Layout.checked, Bool.and_eq_true] at ready
      have body := b.root.issued attributes x ready.1.2
      rw [expand_component, expand_unknown ok.2 absent, expand,
        Layout.no_calls body absent]
    obtain ⟨deps,sub,ready⟩ := wellScoped_member ok.2 listed
    simp only [Layout.checked, Bool.and_eq_true, decide_eq_true_eq] at ready
    have bound := b.root.issued attributes x ready.1.2
    have body := bound.weaken (List.Subset.trans (List.takeWhile_sublist _).subset sub)
    have ne : b.fn ≠ d.fn := fun h => absent (h ▸ sub ready.1.1.1)
    rw [expand, expand, Layout.no_calls body absent]
    simp [Layout.inlineAt, ne, ih ok.2 listed]

theorem File.component_order {f : File} (ok : wellScoped f.components f.layouts = true)
    {b : Layout Attributes} (mem : b ∈ f.layouts) (x : Int) :
    let trace := expand attributes f.layouts (b.root.events attributes x)
    f.componentEvents attributes b.fn x = trace ++ [.component b.fn x (b.fn.invoke x)] ∧
    f.lowered.componentEvents properties b.fn x = trace ++ [.component b.fn x (b.fn.invoke x)] := by
  have body := expand_body ok mem x
  exact ⟨body, by rw [expand_ordered] at body; exact body⟩

end ECMA.JSX
