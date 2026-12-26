import SourceSubset

/- Successful calls return values in the domain read from the original
   declaration. This includes limits and refinements that are erased by
   the storage type, such as binary64 ranks and string-literal unions. -/
namespace Source.Scalar

variable {ps qs : List Kind} {args rest : List Datum} {k : Kind} {v : Datum}
    {text : List Nat} {ds : List Coverage.Decl} {i j : Nat}

theorem Inputs.append (left : Inputs ps args) (right : Inputs qs rest) :
    Inputs (ps ++ qs) (args ++ rest) := by
  induction left with
  | nil => exact right
  | big x _ ih => exact .big x ih
  | bool x _ ih => exact .bool x ih
  | str x valid _ ih => exact .str x valid ih
  | num x h _ ih => exact .num x h ih
  | labels x h _ ih => exact .labels x h ih
  | union x h _ ih => exact .union x h ih
  | array x h _ ih => exact .array x h ih
  | record x h _ ih => exact .record x h ih

theorem Inputs.head (h : Inputs (k :: ps) (v :: args)) :
    ∃ t, argument k v = some t ∧ t.kind = k.runtime ∧ t.observe () = .ok v := by
  cases h <;> simp [argument] <;> exact ⟨rfl, rfl⟩

theorem Inputs.bindable {params : List (List Nat × Kind)}
    (h : Inputs (params.map Prod.snd) args) :
    ∃ env, parameters params args = some env := by
  induction params generalizing args with
  | nil =>
    cases h
    exact ⟨_, rfl⟩
  | cons p params ih =>
    obtain ⟨name, ty⟩ := p
    cases args with
    | nil => cases h
    | cons v args =>
      have tail : Inputs (params.map Prod.snd) args := by cases h <;> assumption
      obtain ⟨_, arg, _⟩ := h.head
      obtain ⟨_, ctx⟩ := ih tail
      simp only [parameters, arg, ctx]
      exact ⟨_, rfl⟩

def CheckedCall (text : List Nat) (ds : List Coverage.Decl) (i j : Nat)
    (args : List Datum) (v : Datum) : Prop :=
  ∃ ps k, signatureOf text ds i = some (ps, k) ∧
    signatureOf text ds j = some (ps ++ [k], .bool) ∧
    Inputs ps args ∧ Inputs [k] [v] ∧ Inputs (ps ++ [k]) (args ++ [v]) ∧
    invoke text ds i args = some (.ok v)

theorem Counterexample.checked {verdict : Verdict} (bad : Counterexample text ds i j args verdict)
    (run : invoke text ds i args = some (.ok v)) : CheckedCall text ds i j args v := by
  obtain ⟨⟨ps, k, body, post, valid, produced⟩, _⟩ := bad
  have h := produced v run
  exact ⟨ps, k, body, post, valid, h, valid.append h, run⟩

theorem Counterexample.rejected (bad : Counterexample text ds i j args .rejected) :
    ∃ v, CheckedCall text ds i j args v ∧
      invoke text ds j (args ++ [v]) = some (.ok (.bool false)) := by
  obtain ⟨v, run, rejected⟩ := bad.2.2
  exact ⟨v, bad.checked run, rejected⟩

theorem Counterexample.contract {f : Fault} (bad : Counterexample text ds i j args (.contract f)) :
    ∃ v, CheckedCall text ds i j args v ∧ invoke text ds j (args ++ [v]) = some (.error f) := by
  obtain ⟨v, run, error⟩ := bad.2.2
  exact ⟨v, bad.checked run, error⟩

-- This rule checks only observable values. A failed call cannot be used as
-- evidence of totality, which is established independently by Total.
theorem produces {α : Type} {body : Term α} {box : α → Datum}
    (run : invoke text ds i args = some (body.execute.map box))
    (valid : body.out.ok = true → Inputs [k] [box body.out.value]) :
    Produces text ds i k args := by
  intro v h
  rw [run, Term.execute, Outcome.observe] at h
  split at h
  · rename_i ok
    cases h
    exact valid ok
  · cases h

def Respects (text : List Nat) (ds : List Coverage.Decl) (i : Nat) : Prop :=
  ∀ ps k, signatureOf text ds i = some (ps, k) →
    ∀ args, Inputs ps args → Produces text ds i k args

theorem respects (sig : signatureOf text ds i = some (ps, k))
    (proof : All ps (Produces text ds i k)) : Respects text ds i := by
  intro qs result h
  rw [sig] at h
  cases h
  exact (all_iff _ _).mp proof

def TypedTotal (text : List Nat) (ds : List Coverage.Decl) (i j : Nat) : Prop :=
  ∃ params result,
    signatureOf text ds i = some (params, result) ∧
    signatureOf text ds j = some (params ++ [result], .bool) ∧
    (∃ args, Inputs params args) ∧
    ∀ args, Inputs params args → ∃ v,
      Returns text ds i j args v ∧ Inputs [result] [v] ∧
      Inputs (params ++ [result]) (args ++ [v]) ∧
      ∀ w, invoke text ds i args = some (.ok w) → v = w

theorem TypedTotal.iff : TypedTotal text ds i j ↔ Total text ds i j ∧ Respects text ds i := by
  constructor
  · rintro ⟨ps, k, body, post, inhabited, laws⟩
    refine ⟨⟨ps, k, body, post, inhabited, ?_⟩, respects body ((all_iff _ _).mpr ?_)⟩
    · intro args h
      obtain ⟨v, returned, _⟩ := laws args h
      exact ⟨v, returned, fun _ => returned.unique⟩
    · intro args h v run
      obtain ⟨w, _, valid, _, unique⟩ := laws args h
      exact unique v run ▸ valid
  · rintro ⟨⟨ps, k, body, post, inhabited, laws⟩, safe⟩
    refine ⟨ps, k, body, post, inhabited, ?_⟩
    intro args h
    obtain ⟨v, returned, _⟩ := laws args h
    have valid := safe ps k body args h v returned.1
    refine ⟨v, returned, valid, h.append valid, ?_⟩
    intro w run
    have := returned.1.symm.trans run
    cases this
    rfl

end Source.Scalar

namespace Source
open Coverage

def ResultLaw (text : List Nat) (ds : List Decl) : Task → Prop
  | .guard _ => True
  | .pair i _ => Scalar.Respects text ds i

def ResultLaws (text : List Nat) (ds : List Decl) : List Task → Prop
  | [] => True
  | t :: ts => ResultLaw text ds t ∧ ResultLaws text ds ts

variable {text : List Nat} {ds : List Decl} {ts : List Task} {i j : Nat}

theorem result_laws_iff : ResultLaws text ds ts ↔ ∀ t ∈ ts, ResultLaw text ds t := by
  induction ts with
  | nil => simp [ResultLaws]
  | cons _ _ ih => simp [ResultLaws, ih]

def TypedProgram (text : List Nat) : Prop :=
  ProgramCorrect text ∧ ∀ ds, declarationsOf text = some ds → ResultLaws text ds (tasks ds)

theorem typed_program (correct : ProgramCorrect text) (read : declarationsOf text = some ds)
    (ranges : ResultLaws text ds (tasks ds)) : TypedProgram text := by
  refine ⟨correct, ?_⟩
  intro other h
  rw [read] at h
  cases h
  exact ranges

-- Lift a failed guard from the finite tag domain to a valid payload.
theorem GuardCounterexample.realized {a : Primitive.Atom} {b : Bool}
    (h : GuardCounterexample text ds i a b) :
    ∃ p v, predicate text ds i = some p ∧ Primitive.Value.Valid v ∧ v.tag = a ∧
      Primitive.accepts p.domain v.tag ∧ (Primitive.callGuard p v).run = some b ∧
      ¬ (b = true ↔ Primitive.accepts p.target v.tag) := by
  obtain ⟨p, parse, allowed, wrong, value⟩ := h
  refine ⟨p, Primitive.representative a, parse, Primitive.representative_valid a,
    Primitive.tag_onto a, ?_⟩
  rw [Primitive.callGuard, Outcome.run_ret, Primitive.tag_onto, ← value]
  exact ⟨allowed, rfl, wrong⟩

theorem TypedProgram.results (typed : TypedProgram text) (read : declarationsOf text = some ds)
    (member : Task.pair i j ∈ tasks ds) : Scalar.TypedTotal text ds i j :=
  Scalar.TypedTotal.iff.mpr ⟨typed.1.total read member, result_laws_iff.mp (typed.2 ds read) _ member⟩

end Source
