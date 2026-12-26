import NamespaceExport

namespace ECMA.Namespaces.Export
open Source

/- Canonical references represent the same ES module instance when
   reached by distinct static paths. Selection of an arbitrary suffix
   remains identical, including missing or private properties. -/
def Reference.follow (modules : List Module) (ref : Reference) (tail : List Ident) :
    Option Reference :=
  match ref.value with
  | none => select modules ref.owner tail
  | some root => do
    let e ← Assignment.select ref.owner.table root tail
    return ⟨ref.owner,ref.route ++ tail,some e⟩

def Reference.identity (ref : Reference) : Ident × Option Scope :=
  (ref.owner.name,ref.value.map Entry.key)

variable {modules : List Module} {m d entry : Module} {left right : Reference}
  {a b : List Ident} {t : Table} {root e : Entry}

theorem publication_key (ok : Assignment.Published t root a e) :
    e.key = a.reverse ++ root.key := by
  induction a generalizing root with
  | nil =>
    have eq : root = e := ok
    simp [eq]
  | cons x rest ih =>
    obtain ⟨_,_,found,_,later⟩ := ok
    rw [ih later,(lookup_here found).2,List.reverse_cons,List.append_assoc]
    rfl

theorem publication_mem (hm : root ∈ t) (ok : Assignment.Published t root a e) : e ∈ t := by
  induction a generalizing root with
  | nil =>
    have eq : root = e := ok
    exact eq ▸ hm
  | cons x rest ih =>
    obtain ⟨_,_,found,_,later⟩ := ok
    exact ih (lookup_here found).1 later

theorem Route.member (route : Route modules m a left) (value : left.value = some e) :
    e ∈ left.owner.table := by
  obtain ⟨_,_,_,_,found,_,published⟩ := route.terminal value
  exact publication_mem (lookup_here found).1 published

theorem Route.canonical (ok : Route modules m a left) :
    left.route = ((left.value.map Entry.key).getD []).reverse ∧
      select modules left.owner left.route = some left := by
  induction a generalizing m with
  | nil =>
    rw [Route] at ok
    subst left
    exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rcases ok with ⟨missing,root,result,found,visible,published,rfl⟩ | ⟨_,_,_,_,more⟩
    · constructor
      · change x :: xs = result.key.reverse
        rw [publication_key published,(lookup_here found).2]
        simp
      · apply select_iff.mpr
        exact .inl ⟨missing,root,result,found,visible,published,rfl⟩
    exact ih more

theorem Route.identity_iff (order : Ordered modules entry) (hm : m ∈ modules) (hd : d ∈ modules)
    (p : Route modules m a left) (q : Route modules d b right) :
    left.identity = right.identity ↔ left = right := by
  refine ⟨fun eq => ?_,fun same => congrArg Reference.identity same⟩
  obtain ⟨key,value⟩ := Prod.mk.inj eq
  have owner := Project.unique_name order.distinct (p.earlier order hm).1 (q.earlier order hd).1 key
  obtain ⟨x,first⟩ := p.canonical
  obtain ⟨y,second⟩ := q.canonical
  have path : left.route = right.route := by rw [x,y,value]
  rw [owner,path] at first
  exact Option.some.inj (first.symm.trans second)

theorem Route.extend (ok : Route modules m a left) (tail : List Ident) :
    select modules m (a ++ tail) = left.follow modules tail := by
  induction a generalizing m with
  | nil =>
    rw [Route] at ok
    subst left
    rfl
  | cons x xs ih =>
    rcases ok with ⟨missing,root,result,found,visible,published,rfl⟩ |
      ⟨forward,owner,edge,chosen,more⟩
    · have selected := Assignment.select_iff.mpr published
      unfold Assignment.select at selected
      simp [select,missing,own,found,visible,Reference.follow,Assignment.select,selected,_root_.guard]
    · simp [select,edge,chosen,ih more]

theorem Route.shared (order : Ordered modules entry) (hm : m ∈ modules) (hd : d ∈ modules)
    (p : Route modules m a left) (q : Route modules d b right)
    (same : left.identity = right.identity) (tail : List Ident) :
    select modules m (a ++ tail) = select modules d (b ++ tail) := by
  rw [p.extend,q.extend,(p.identity_iff order hm hd q).mp same]

variable {ts js : Sources} {f : File}

theorem Corresponds.shared (h : Corresponds ts js f) (last : f.modules.getLast? = some entry)
    (p : Route f.modules entry a left) (q : Route f.modules entry b right)
    (same : left.identity = right.identity) (tail : List Ident) (xs : List Int) :
    f.invoke (a ++ tail) xs = f.invoke (b ++ tail) xs := by
  obtain ⟨source,order⟩ := h.order
  obtain rfl := Option.some.inj (order.1.symm.trans last)
  have hm := List.mem_of_getLast? order.1
  have eq := p.shared order hm hm q same tail
  simp [File.invoke,order.1,eq]

-- Completeness of the public call interface for the declared arity.
-- Every exposed implementation gets a task even in a dependency with
-- no direct uses. Calls can be observed independently of its verdict.
theorem Corresponds.invokes {fn : Function} (h : Corresponds ts js f)
    (last : f.modules.getLast? = some entry) (p : Route f.modules entry a left)
    (value : left.value = some e) (body : e.fn = some fn) (implementation : fn.result = none)
    (xs : List Int) (arity : xs.length = fn.params.length) :
    ∃ out, f.invoke a xs = some out ∧ Observed f a xs out := by
  obtain ⟨source,order⟩ := h.order
  obtain rfl := Option.some.inj (order.1.symm.trans last)
  have owner := (p.earlier order (List.mem_of_getLast? order.1)).1
  have impl : e.implementation = true := by simp [Entry.implementation,body,implementation]
  have key : relocate f.modules left.owner e ∈ f.tasks.map Task.entry := by
    rw [h.allImplementations]
    exact List.mem_flatMap.mpr ⟨left.owner,owner,
      List.mem_map_of_mem (List.mem_filter.mpr ⟨p.member value,impl⟩)⟩
  let sought := fun q : Task => decide (q.entry = relocate f.modules left.owner e)
  cases found : f.tasks.find? sought with
  | none =>
    obtain ⟨q,listed,eq⟩ := List.mem_map.mp key
    exact (List.find?_eq_none.mp found q listed (decide_eq_true eq)).elim
  | some task =>
    have same := of_decide_eq_true (List.find?_some (p := sought) found)
    have actual := (h.checked task (List.mem_of_find?_eq_some found)).1.1.1
    rw [same] at actual
    simp [relocate,body] at actual
    have count : xs.length = task.body.params.length := by rw [← actual]; exact arity
    have invoked : f.invoke a xs = some (task.actual.value xs) := by
      unfold sought at found
      simp [File.invoke,order.1,select_iff.mpr p,value,found,count,_root_.guard]
    exact ⟨_,invoked,h.invoked invoked⟩

end ECMA.Namespaces.Export
