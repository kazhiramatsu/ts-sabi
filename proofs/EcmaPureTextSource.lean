import EcmaPureTextEval
import EcmaSource

/- Replace just the final execution evidence of each ordinary ECMA
   correspondence. Forgetting the access checks recovers exactly the
   original source and JavaScript theorems. -/
namespace ECMA.Purity.Text
open Primitive Coverage Source.Scalar

def Applies (p : Program) (i : Nat) (vs : List Value) (c : Completion) : Prop :=
  ∃ f, p[i]? = some f ∧ findProc p f.file f.name = some f ∧ CleanRun p (start f vs) c

def Mirrors (p : Program) (text : List Nat) (ds : List Decl) (i : Nat) (args : List Datum) : Prop :=
  ECMA.Mirrors p text ds i args ∧
    ∀ vs c, args.mapM value = some vs → ECMA.Applies p i vs c → Applies p i vs c

def Function (p : Program) (text : List Nat) (ds : List Decl) (i : Nat) : Prop :=
  ∃ ps k, signatureOf text ds i = some (ps,k) ∧ ∀ args, Inputs ps args → Mirrors p text ds i args

def Guard (p : Program) (text : List Nat) (ds : List Decl) (i : Nat) : Prop :=
  ∃ pred, Source.predicate text ds i = some pred ∧
    ∀ v : Value, v.Valid → accepts pred.domain v.tag →
      Applies p i [v] (.ok (.bool (Primitive.eval v.tag pred.body)))

def FollowsTask (p : Program) (text : List Nat) (ds : List Decl) : Task → Prop
  | .pair i j => Function p text ds i ∧ Function p text ds j
  | .guard i => Guard p text ds i

def Follows (p : Program) (text : List Nat) (ds : List Decl) : List Task → Prop
  | [] => True
  | t :: ts => FollowsTask p text ds t ∧ Follows p text ds ts

variable {p : Program} {text : List Nat} {ds : List Decl} {i j : Nat} {args : List Datum}
    {ps : List Kind} {k : Kind} {vs : List Value} {c : Completion}

theorem Applies.forget (checked : Applies p i vs c) : ECMA.Applies p i vs c := by
  obtain ⟨f,slot,found,trace⟩ := checked
  exact ⟨f,slot,found,trace.forget⟩

theorem mirrors_observed {α : Type} {box : α → Datum} {wrap : α → Value} {r : Except Fault α}
    (parsed : Source.Scalar.invoke text ds i args = some (r.map box))
    (inputs : args.mapM value = some vs)
    (projects : ∀ x, value (box x) = some (wrap x))
    (safe : Allowed r) (run : Applies p i vs (observe wrap r)) : Mirrors p text ds i args := by
  refine ⟨ECMA.mirrors_observed parsed inputs projects safe run.forget,?_⟩
  intro ws d equal executed
  obtain rfl := Option.some.inj (inputs.symm.trans equal)
  obtain rfl := executed.unique run.forget
  exact run

theorem function (sig : signatureOf text ds i = some (ps,k))
    (proof : All ps (Mirrors p text ds i)) : Function p text ds i :=
  ⟨ps,k,sig,(all_iff _ _).mp proof⟩

theorem guard {pred : Primitive.Predicate} (parsed : Source.predicate text ds i = some pred)
    (proof : ∀ v : Value, v.Valid → accepts pred.domain v.tag →
      Applies p i [v] (.ok (.bool (Primitive.eval v.tag pred.body)))) : Guard p text ds i :=
  ⟨pred,parsed,proof⟩

theorem Function.forget (checked : Function p text ds i) : ECMA.Function p text ds i := by
  obtain ⟨ps,k,sig,proof⟩ := checked
  exact ⟨ps,k,sig,fun xs valid => (proof xs valid).1⟩

theorem Guard.forget (checked : Guard p text ds i) : ECMA.Guard p text ds i := by
  obtain ⟨pred,parsed,proof⟩ := checked
  exact ⟨pred,parsed,fun v valid allowed => (proof v valid allowed).forget⟩

theorem Function.applies (checked : Function p text ds i)
    (sig : signatureOf text ds i = some (ps,k)) (valid : Inputs ps args)
    (mapped : args.mapM value = some vs) (ran : ECMA.Applies p i vs c) : Applies p i vs c := by
  obtain ⟨_,_,other,proof⟩ := checked
  cases other.symm.trans sig
  exact (proof _ valid).2 _ _ mapped ran

theorem follows_iff {ts : List Task} :
    Follows p text ds ts ↔ ∀ t ∈ ts, FollowsTask p text ds t := by
  induction ts with
  | nil => simp [Follows]
  | cons _ _ ih => simp [Follows,ih]

theorem Follows.forget {ts : List Task} (checked : Follows p text ds ts) :
    ECMA.Follows p text ds ts := by
  apply ECMA.follows_iff.mpr
  intro task member
  have proof := follows_iff.mp checked _ member
  cases task with
  | pair => exact ⟨Function.forget proof.1,Function.forget proof.2⟩
  | guard => exact Guard.forget proof

end ECMA.Purity.Text
