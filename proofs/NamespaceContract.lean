import NamespaceEval

namespace ECMA.Namespaces
open Source

/- Pair obligations by lexical scope, not by the last component of a
   dotted name. Both sides can call other implementations. The right-hand
   side of the equality cannot depend on the result parameter. -/
def Entry.implementation (e : Entry) : Bool := e.fn.any fun f => f.result.isNone

def Entry.specification (e : Entry) : Bool := e.fn.any fun f => f.result.isSome

def Entry.postKey (e : Entry) : Scope := (e.name ++ Effect.ensures) :: e.scope

def Contract (t : Table) (e : Entry) (body post : Function) : Prop :=
  e.fn = some body ∧ body.result = none ∧
    ∃ d, lookup t e.scope (e.name ++ Effect.ensures) = some d ∧ d.fn = some post ∧
      post.result.isSome ∧ post.params.length = body.params.length

def Satisfies (t : Table) (e : Entry) : Prop :=
  ∃ body post, Contract t e body post ∧
    ∀ xs : List Int, xs.length = body.params.length →
      ∃ v, Returns t e.scope body xs v ∧ Returns t e.scope post xs v

structure Witness where
  name : Ident
  inputs : List Int
  returned : Int
  wanted : Int
  deriving DecidableEq, Repr

def Reproduces (t : Table) (e : Entry) (w : Witness) : Prop :=
  ∃ body post, Contract t e body post ∧ e.qualified = w.name ∧
    w.inputs.length = body.params.length ∧ Returns t e.scope body w.inputs w.returned ∧
    Returns t e.scope post w.inputs w.wanted ∧ w.returned ≠ w.wanted

def Violates (t : Table) (w : Witness) : Prop :=
  ∃ e ∈ t, Reproduces t e w

variable {t : Table} {e : Entry} {body post : Function}

theorem Contract.implementation (h : Contract t e body post) : e.implementation = true := by
  simp [Entry.implementation,h.1,h.2.1]

theorem Contract.origin (h : Contract t e body post) :
    ∃ d ∈ t, d.key = e.postKey ∧ d.fn = some post ∧ d.specification = true := by
  obtain ⟨_,_,d,found,spec,has,_⟩ := h
  exact ⟨d,(lookup_here found).1,(lookup_here found).2,spec,by simp [Entry.specification,spec,has]⟩

theorem Contract.unique {a b : Function} (h : Contract t e body post) (k : Contract t e a b) :
    body = a ∧ post = b := by
  obtain ⟨_,_,d,found,_,_,_⟩ := h
  obtain ⟨_,_,v,other,_,_,_⟩ := k
  grind

theorem Reproduces.refutes {w : Witness} (h : Reproduces t e w) :
    ¬Satisfies t e := by
  rintro ⟨_,_,other,ok⟩
  obtain ⟨f,p,pair,_,len,actual,wanted,bad⟩ := h
  obtain ⟨rfl,rfl⟩ := pair.unique other
  obtain ⟨v,a,b⟩ := ok w.inputs len
  exact bad ((actual.unique a).trans (wanted.unique b).symm)

theorem Violates.refutes {w : Witness} (h : Violates t w) :
    ¬∀ e ∈ t, e.implementation = true → Satisfies t e := by
  intro all
  obtain ⟨d,mem,bad⟩ := h
  have implementation : d.implementation = true := by
    obtain ⟨_,_,pair,_⟩ := bad
    exact pair.implementation
  exact bad.refutes (all d mem implementation)

structure Task where
  entry : Entry
  body : Function
  post : Function
  actual : Term
  expected : Term
  deriving DecidableEq, Repr

def Task.error (q : Task) : Term := .binary .sub q.actual q.expected

def Task.samples (q : Task) : Nat :=
  ((List.range q.body.params.length).map (fun i => q.error.degree i + 1)).prod

def Task.costOK (q : Task) : Bool := q.samples ≤ 4096 && q.samples * q.error.nodes ≤ 65536

def taskFor (t : Table) (e : Entry) : Option Task := do
  let body ← e.fn
  _root_.guard body.result.isNone
  let d ← lookup t e.scope (e.name ++ Effect.ensures)
  let post ← d.fn
  _root_.guard (post.result.isSome && post.params.length == body.params.length)
  let q := Task.mk e body post (← compile t e.scope body) (← compile t e.scope post)
  _root_.guard q.costOK
  return q

def Task.Valid (t : Table) (q : Task) : Prop :=
  Contract t q.entry q.body q.post ∧
    compile t q.entry.scope q.body = some q.actual ∧
    compile t q.entry.scope q.post = some q.expected

def Task.witness (q : Task) (xs : List Int) : Witness :=
  ⟨q.entry.qualified,xs,q.actual.value xs,q.expected.value xs⟩

def Task.failure (q : Task) : Option Witness :=
  (q.error.failure q.body.params.length).map q.witness

variable {q : Task}

theorem taskFor_valid (parsed : taskFor t e = some q) :
    q.entry = e ∧ q.Valid t ∧ q.costOK = true := by
  simp [taskFor,bind,Option.bind_eq_some_iff,_root_.guard,failure] at parsed
  obtain ⟨f,h,notPost,d,lookupD,p,k,⟨has,len⟩,a,ac,b,bc,cost,rfl⟩ := parsed
  exact ⟨rfl,⟨⟨h,notPost,d,lookupD,k,has,len⟩,ac,bc⟩,cost⟩

theorem Task.Valid.runs (h : q.Valid t) (xs : List Int) (arity : xs.length = q.body.params.length) :
    Returns t q.entry.scope q.body xs (q.actual.value xs) ∧
      Returns t q.entry.scope q.post xs (q.expected.value xs) := by
  obtain ⟨_,_,_,_,_,_,le⟩ := h.1
  exact ⟨compile_returns h.2.1 xs arity, compile_returns h.2.2 xs (arity.trans le.symm)⟩

theorem Task.Valid.proves (h : q.Valid t) (success : q.failure = none) : Satisfies t q.entry := by
  rw [failure,Option.map_eq_none_iff,Term.failure_none] at success
  refine ⟨q.body,q.post,h.1,?_⟩
  intro xs arity
  obtain ⟨actual,expected⟩ := h.runs xs arity
  have eq := success xs arity
  simp only [error,Term.value,Operator.apply,Int.sub_eq_zero] at eq
  exact ⟨_,actual,eq.symm ▸ expected⟩

theorem Task.Valid.reproduces {w : Witness} (h : q.Valid t)
    (found : q.failure = some w) : Reproduces t q.entry w := by
  obtain ⟨xs,bad,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨len,ne⟩ := Term.failure_some bad
  obtain ⟨actual,expected⟩ := h.runs xs len
  simp only [error,Term.value,Operator.apply,Ne,Int.sub_eq_zero] at ne
  exact ⟨q.body,q.post,h.1,rfl,len,actual,expected,ne⟩

theorem Task.Valid.refutes {w : Witness} (h : q.Valid t) (mem : q.entry ∈ t)
    (found : q.failure = some w) : Violates t w :=
  ⟨q.entry,mem,h.reproduces found⟩

end ECMA.Namespaces
