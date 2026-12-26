import EcmaPureTextSource

/- Results for the TypeScript domains only. Every implementation input
   and every contract input obtains a clean execution proof separately,
   so a true postcondition cannot mask an external property access. -/
namespace ECMA.Purity.Text
open Primitive Source.Scalar Coverage

structure Certified (p : Program) : Prop where
  closed : Closed p
  scope : Scoped p
  approved : Approved p
  bounded : Bounded p

-- CleanRun proves isolation at each individual transition. The additional
-- host quantifier expresses the promised completion with an empty trace.
def Always (p : Program) (i : Nat) (vs : List Value) (c : Completion) : Prop :=
  ∃ f, p[i]? = some f ∧ findProc p f.file f.name = some f ∧ CleanRun p (start f vs) c ∧
    ∀ {σ : Type} (host : Host σ) (w : σ),
      execute p host (cost p f) (start f vs) w = (.done c,w,[])

def Contract (p : Program) (text : List Nat) (ds : List Decl) (i j : Nat) : Prop :=
  ∃ ps k, signatureOf text ds i = some (ps, k) ∧
    signatureOf text ds j = some (ps ++ [k], .bool) ∧ (∃ args, Inputs ps args) ∧
    ∀ args, Inputs ps args → ∃ v vs x, Inputs [k] [v] ∧ args.mapM value = some vs ∧
      value v = some x ∧ Always p i vs (.ok x) ∧ Always p j (vs ++ [x]) (.ok (.bool true))

def Predicate (p : Program) (text : List Nat) (ds : List Decl) (i : Nat) : Prop :=
  ∃ pred, Source.predicate text ds i = some pred ∧
    ∀ v : Value, v.Valid → accepts pred.domain v.tag →
      ∃ b, Always p i [v] (.ok (.bool b)) ∧ (b = true ↔ accepts pred.target v.tag)

def Satisfies (p : Program) (text : List Nat) (ds : List Decl) : Task → Prop
  | .pair i j => Contract p text ds i j
  | .guard i => Predicate p text ds i

variable {p : Program} {text : List Nat} {ds : List Decl}
    {i : Nat} {vs : List Value} {c d : Completion}


theorem Certified.always (cert : Certified p) : Always p i vs c ↔ Applies p i vs c := by
  constructor
  · rintro ⟨f,slot,found,trace,_⟩
    exact ⟨f,slot,found,trace⟩
  · rintro ⟨f,slot,found,trace⟩
    refine ⟨f,slot,found,trace,?_⟩
    intro σ host w
    have member := List.mem_of_getElem? slot
    rw [trace.unchanged, (cert.bounded.run_iff member vs).mpr trace.forget]

theorem Always.unique (a : Always p i vs c) (b : Always p i vs d) : c = d := by
  obtain ⟨f,slot,_,left,_⟩ := a
  obtain ⟨g,other,_,right,_⟩ := b
  obtain rfl := Option.some.inj (slot.symm.trans other)
  exact left.forget.unique right.forget

theorem Always.trace (a : Always p i vs c) {f : Proc} (slot : p[i]? = some f) :
    CleanRun p (start f vs) c := by
  obtain ⟨_,other,_,proof,_⟩ := a
  obtain rfl := Option.some.inj (slot.symm.trans other)
  exact proof

-- In particular, the proof is available for all valid postcondition
-- arguments, independently of whether the implementation can return them.
theorem Certified.function {ps : List Kind} {k : Kind} {args : List Datum}
    (cert : Certified p) (checked : Function p text ds i)
    (sig : signatureOf text ds i = some (ps,k)) (valid : Inputs ps args) :
    ∃ vs result c, args.mapM value = some vs ∧
      Source.Scalar.invoke text ds i args = some result ∧ completion result = some c ∧
      Always p i vs c := by
  obtain ⟨vs,result,c,mapped,invoked,converted,ran⟩ := checked.forget.inputs sig valid
  exact ⟨vs,result,c,mapped,invoked,converted,cert.always.mpr (checked.applies sig valid mapped ran)⟩

theorem Certified.satisfies (cert : Certified p)
    (checked : Follows p text ds (Source.tasks ds)) (ok : TypedProgram p text ds)
    {task : Task} (member : task ∈ Source.tasks ds) : Satisfies p text ds task := by
  have law := ok.laws task member
  have clean := follows_iff.mp checked task member
  cases task with
  | pair i j =>
    obtain ⟨ps,k,body,post,inhabited,all⟩ := law
    refine ⟨ps,k,body,post,inhabited,?_⟩
    intro args valid
    obtain ⟨v,typed,vs,x,ha,hv,returned,holds⟩ := all args valid
    have allArgs : (args ++ [v]).mapM value = some (vs ++ [x]) := by
      simp [List.mapM_append,ha,hv]
    exact ⟨v,vs,x,typed,ha,hv,
      cert.always.mpr (clean.1.applies body valid ha returned),
      cert.always.mpr (clean.2.applies post (valid.append typed) allArgs holds)⟩
  | guard i =>
    obtain ⟨pred,parsed,all⟩ := law
    obtain ⟨_,other,checkedGuard⟩ := clean
    obtain rfl := Option.some.inj (parsed.symm.trans other)
    refine ⟨pred,parsed,?_⟩
    intro v valid accepted
    obtain ⟨b,out,iff⟩ := all v valid accepted
    have proved := checkedGuard v valid accepted
    have eq := proved.forget.unique out
    rw [eq] at proved
    exact ⟨b,cert.always.mpr proved,iff⟩

end ECMA.Purity.Text
