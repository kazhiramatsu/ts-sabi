import NamespaceAssignmentRead

namespace ECMA.Namespaces.Assignment
open Source

/- A consumer starts with the very reference stored in module.exports.
   Every additional component must select an exported member. A lexical
   declaration hidden in an initializer is not an own property. -/
def Published (t : Table) : Entry → List Ident → Entry → Prop
  | root, [], e => root = e
  | root, name :: rest, e =>
    ∃ child, root.fn = none ∧ lookup t root.key name = some child ∧
      child.exported = true ∧ Published t child rest e

def select (t : Table) (root : Entry) (path : List Ident) :=
  path.foldlM (member t) root

theorem member_iff {t : Table} {root child : Entry} {name : Ident} :
    member t root name = some child ↔
      root.fn = none ∧ lookup t root.key name = some child ∧ child.exported = true := by
  simp [member,_root_.guard,failure,bind,Option.bind_eq_some_iff]

theorem select_iff {t : Table} {root e : Entry} {path : List Ident} :
    select t root path = some e ↔ Published t root path e := by
  induction path generalizing root with
  | nil => simp [select,Published]
  | cons name rest ih =>
    change (name :: rest).foldlM (member t) root = some e ↔ _
    rw [List.foldlM_cons,Published]
    change (member t root name).bind (fun d => select t d rest) = some e ↔ _
    simp only [Option.bind_eq_some_iff,member_iff,ih,and_assoc]

theorem select_private {t : Table} {root d : Entry} {name : Ident}
    (h : lookup t root.key name = some d) (hidden : d.exported = false) (rest : List Ident) :
    select t root (name :: rest) = none := by
  rw [select,List.foldlM_cons,member_private h hidden]
  rfl

def File.taskAt (f : File) (path : List Ident) : Option Task := do
  let selected ← select f.table f.root path
  f.tasks.find? fun q => decide (q.entry = selected)

def File.invoke (f : File) (path : List Ident) (xs : List Int) : Option Int := do
  let q ← f.taskAt path
  _root_.guard (xs.length == q.body.params.length)
  return q.actual.value xs

-- A nullary function can itself be the export. For an object, invoke
-- its main method. No call occurs at module initialization time.
def File.mainPath (f : File) : List Ident :=
  if f.root.fn.isSome then [] else [letters "main"]

def File.main (f : File) := f.invoke f.mainPath []

def File.Correct (f : File) : Prop :=
  ∀ e ∈ f.table, e.implementation = true → Satisfies f.table e

variable {ts js : List Nat} {f : File} {path : List Ident} {xs : List Int} {out : Int}

theorem taskAt_found {q : Task} (ok : f.taskAt path = some q) :
    q ∈ f.tasks ∧ Published f.table f.root path q.entry := by
  obtain ⟨e,selected,found⟩ := Option.bind_eq_some_iff.mp ok
  have eq := of_decide_eq_true
    (List.find?_some (p := fun (task : Task) => decide (task.entry = e)) found)
  exact ⟨List.mem_of_find?_eq_some found,eq.symm ▸ select_iff.mp selected⟩

theorem Corresponds.invoked (h : Corresponds ts js f) (call : f.invoke path xs = some out) :
    ∃ e ∈ f.table, ∃ body post, Published f.table f.root path e ∧
      Contract f.table e body post ∧ xs.length = body.params.length ∧
      Returns f.table e.scope body xs out := by
  obtain ⟨q,found,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨_,arity,eq⟩ := Option.bind_eq_some_iff.mp call
  simp [_root_.guard,failure] at arity
  cases eq
  obtain ⟨mem,visible⟩ := taskAt_found found
  obtain ⟨valid,_,present⟩ := h.checked q mem
  exact ⟨q.entry,present,q.body,q.post,visible,valid.1,arity,(valid.runs xs arity).1⟩

theorem Corresponds.invoke_correct (h : Corresponds ts js f) (all : f.Correct)
    (call : f.invoke path xs = some out) :
    ∃ e ∈ f.table, ∃ body post, Published f.table f.root path e ∧
      Contract f.table e body post ∧ xs.length = body.params.length ∧
      Returns f.table e.scope body xs out ∧ Returns f.table e.scope post xs out := by
  obtain ⟨e,mem,body,post,publicPath,pair,arity,got⟩ := h.invoked call
  obtain ⟨_,_,other,holds⟩ := all e mem pair.implementation
  obtain ⟨rfl,rfl⟩ := pair.unique other
  obtain ⟨v,response,expected⟩ := holds xs arity
  obtain rfl := got.unique response
  exact ⟨e,mem,_,_,publicPath,pair,arity,got,expected⟩

theorem Corresponds.main_returns (h : Corresponds ts js f) (call : f.main = some out) :
    ∃ e ∈ f.table, ∃ body post, Published f.table f.root f.mainPath e ∧
      Contract f.table e body post ∧ ([] : List Int).length = body.params.length ∧
      Returns f.table e.scope body [] out := h.invoked call

end ECMA.Namespaces.Assignment
