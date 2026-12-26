import EcmaPureContract

/- Recursive functions may have no uniform execution limit. For each
   typed input, one finite threshold works for every host, state and
   larger fuel. Every shorter prefix is isolated as well. -/
namespace ECMA.Purity.Recursive
open Primitive Source.Scalar Coverage

structure Certified (p : Program) : Prop where
  closed : Closed p
  scope : Scoped p
  isolated : Isolated p

def Always (p : Program) (i : Nat) (vs : List Value) (c : Completion) : Prop :=
  ∃ f, p[i]? = some f ∧ findProc p f.file f.name = some f ∧
    ∃ limit, ∀ fuel ≥ limit, ∀ {σ : Type} (host : Host σ) (w : σ),
      execute p host fuel (start f vs) w = (.done c, w, [])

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

theorem Certified.prefix (cert : Certified p) {f : Proc} (member : f ∈ p)
    {σ : Type} (host : Host σ) (w : σ) (fuel : Nat) :
    execute p host fuel (start f vs) w = (run p fuel (start f vs),w,[]) :=
  Purity.isolated cert.closed cert.scope cert.isolated member vs host w fuel

theorem Certified.always (cert : Certified p) : Always p i vs c ↔ Applies p i vs c := by
  constructor
  · rintro ⟨f,slot,found,limit,every⟩
    have ran := every limit (Nat.le_refl _) (σ := Unit) (fun _ w => (none,w)) ()
    rw [cert.prefix (List.mem_of_getElem? slot)] at ran
    exact ⟨f,slot,found,run_sound (congrArg Prod.fst ran)⟩
  · rintro ⟨f,slot,found,ran⟩
    obtain ⟨limit,complete⟩ := ran.eventually
    refine ⟨f,slot,found,limit,?_⟩
    intro fuel enough σ host w
    rw [cert.prefix (List.mem_of_getElem? slot), complete fuel enough]

theorem Always.unique (left : Always p i vs c) (right : Always p i vs d) : c = d := by
  obtain ⟨f,slot,_,m,a⟩ := left
  obtain ⟨g,other,_,n,b⟩ := right
  obtain rfl := Option.some.inj (slot.symm.trans other)
  have eq := (a (max m n) (Nat.le_max_left _ _) (fun _ w => (none,w)) ()).symm.trans
    (b (max m n) (Nat.le_max_right _ _) _ _)
  exact Result.done.inj (congrArg Prod.fst eq)

theorem Certified.satisfies (cert : Certified p) (ok : TypedProgram p text ds)
    {task : Task} (member : task ∈ Source.tasks ds) : Satisfies p text ds task := by
  have law := ok.laws task member
  cases task with
  | pair i j =>
    obtain ⟨ps, k, body, post, inhabited, all⟩ := law
    refine ⟨ps, k, body, post, inhabited, ?_⟩
    intro args valid
    obtain ⟨v, typed, vs, x, ha, hv, returned, holds⟩ := all args valid
    exact ⟨v, vs, x, typed, ha, hv, cert.always.mpr returned, cert.always.mpr holds⟩
  | guard i =>
    obtain ⟨pred, read, all⟩ := law
    refine ⟨pred, read, ?_⟩
    intro v valid accepted
    obtain ⟨b, out, iff⟩ := all v valid accepted
    exact ⟨b, cert.always.mpr out, iff⟩

end ECMA.Purity.Recursive
