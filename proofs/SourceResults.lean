import SourceProgram

/- Expose the input and output guarantee of ProgramCorrect without
   generated terms, search witnesses or a Verdict comparison. -/
namespace Source.Scalar
open Primitive

theorem input_exists (ks : List Kind) : ∃ args, Inputs ks args := by
  induction ks with
  | nil => exact ⟨[], .nil⟩
  | cons k ks ih =>
    obtain ⟨_, h⟩ := ih
    cases k with
    | bool => exact ⟨_, .bool false h⟩
    | big => exact ⟨_, .big 0 h⟩
    | num => exact ⟨_, .num .nan (by decide) h⟩
    | str => exact ⟨_, .str [] (by decide) h⟩
    | union d => exact ⟨_, .union _ d.example h⟩
    | array e => exact ⟨_, .array [] e.empty h⟩
    | record s => exact ⟨_, .record s.sample s.sample_valid h⟩
    | labels d => exact ⟨_, .labels d.first List.mem_cons_self h⟩

theorem Inputs.length {params : List Kind} {args : List Datum} (h : Inputs params args) :
    params.length = args.length := by
  induction h <;> simp_all

variable {text : List Nat} {ds : List Coverage.Decl} {i j : Nat} {args : List Datum}

def Returns (text : List Nat) (ds : List Coverage.Decl) (i j : Nat)
    (args : List Datum) (v : Datum) : Prop :=
  invoke text ds i args = some (.ok v) ∧
    invoke text ds j (args ++ [v]) = some (.ok (.bool true))

theorem Returns.unique {v w : Datum} (h : Returns text ds i j args v)
    (other : Returns text ds i j args w) : v = w := by
  have := h.1.symm.trans other.1
  cases this
  rfl

def Describes (text : List Nat) (ds : List Coverage.Decl) (i j : Nat)
    (args : List Datum) : Verdict → Prop
  | .accepted => ∃ v, Returns text ds i j args v
  | .implementation f => invoke text ds i args = some (.error f)
  | .contract f => ∃ v, invoke text ds i args = some (.ok v) ∧
      invoke text ds j (args ++ [v]) = some (.error f)
  | .rejected => ∃ v, invoke text ds i args = some (.ok v) ∧
      invoke text ds j (args ++ [v]) = some (.ok (.bool false))

theorem judge_iff {verdict : Verdict} :
    judge text ds i j args = some verdict ↔ Describes text ds i j args verdict := by
  cases h : invoke text ds i args with
  | none => cases verdict <;> simp [Describes, Returns, judge, h]
  | some result =>
    cases result with
    | error f => cases verdict <;> simp [Describes, Returns, judge, h]
    | ok v =>
      cases hp : invoke text ds j (args ++ [v]) with
      | none => cases verdict <;> simp [Describes, Returns, judge, h, hp]
      | some post =>
        cases post with
        | error => cases verdict <;> simp [Describes, Returns, judge, h, hp]
        | ok value =>
          cases value <;> cases verdict <;> simp [Describes, Returns, judge, h, hp]
          all_goals split <;> simp

theorem accepted_iff :
    judge text ds i j args = some .accepted ↔ ∃ v, Returns text ds i j args v :=
  judge_iff

def Produces (text : List Nat) (ds : List Coverage.Decl) (i : Nat)
    (result : Kind) (args : List Datum) : Prop :=
  ∀ v, invoke text ds i args = some (.ok v) → Inputs [result] [v]

-- Even for a rejected postcondition, its input must be well typed.
def Counterexample (text : List Nat) (ds : List Coverage.Decl) (i j : Nat)
    (args : List Datum) (verdict : Verdict) : Prop :=
  (∃ ps result, signatureOf text ds i = some (ps, result) ∧
    signatureOf text ds j = some (ps ++ [result], .bool) ∧ Inputs ps args ∧
    Produces text ds i result args) ∧
  verdict ≠ .accepted ∧ Describes text ds i j args verdict

theorem implementation_fault {ps : List Kind} {k : Kind} {f : Fault}
    (body : signatureOf text ds i = some (ps, k))
    (post : signatureOf text ds j = some (ps ++ [k], .bool))
    (valid : Inputs ps args) (failed : judge text ds i j args = some (.implementation f)) :
    Counterexample text ds i j args (.implementation f) := by
  have fault : invoke text ds i args = some (.error f) := judge_iff.mp failed
  refine ⟨⟨ps, k, body, post, valid, ?_⟩, by simp, fault⟩
  intro v h
  rw [fault] at h
  cases h

theorem Counterexample.refutes {verdict : Verdict}
    (bad : Counterexample text ds i j args verdict) : ¬ CorrectPair text ds i j := by
  obtain ⟨⟨_, _, body, _, inputs, _⟩, wrong, desc⟩ := bad
  rintro ⟨_, _, sig, _, law⟩
  rw [body] at sig
  cases sig
  exact wrong (Option.some.inj ((judge_iff.mpr desc).symm.trans (law _ inputs)))

def Total (text : List Nat) (ds : List Coverage.Decl) (i j : Nat) : Prop :=
  ∃ params result,
    signatureOf text ds i = some (params, result) ∧
    signatureOf text ds j = some (params ++ [result], .bool) ∧
    (∃ args, Inputs params args) ∧
    ∀ args, Inputs params args → ∃ v, Returns text ds i j args v ∧
      ∀ w, Returns text ds i j args w → v = w

theorem total_iff : CorrectPair text ds i j ↔ Total text ds i j := by
  constructor
  · rintro ⟨ps, result, body, post, h⟩
    refine ⟨ps, result, body, post, input_exists ps, ?_⟩
    intro args valid
    obtain ⟨v, returned⟩ := accepted_iff.mp (h args valid)
    exact ⟨v, returned, fun _ => returned.unique⟩
  · rintro ⟨ps, result, body, post, _, h⟩
    refine ⟨ps, result, body, post, ?_⟩
    intro args valid
    obtain ⟨v, returned, _⟩ := h args valid
    exact accepted_iff.mpr ⟨v, returned⟩

end Source.Scalar

namespace Source
open Coverage

def GuardCounterexample (text : List Nat) (ds : List Decl) (id : Nat)
    (x : Primitive.Atom) (b : Bool) : Prop :=
  ∃ p, predicate text ds id = some p ∧ Primitive.accepts p.domain x ∧
    ¬ (Primitive.eval x p.body = true ↔ Primitive.accepts p.target x) ∧ Primitive.eval x p.body = b

theorem GuardCounterexample.refutes {text : List Nat} {ds : List Decl}
    {i : Nat} {x : Primitive.Atom} {b : Bool} (h : GuardCounterexample text ds i x b) :
    ¬ GuardCorrect text ds i := by
  obtain ⟨p, read, accepted, bad, _⟩ := h
  intro correct
  exact bad ((Primitive.valid_iff p).mp ((guard_correct read).mpr correct) x accepted)

theorem ProgramCorrect.total {text : List Nat} (h : ProgramCorrect text)
    {ds : List Decl} (read : declarationsOf text = some ds)
    {i j : Nat} (pair : Task.pair i j ∈ tasks ds) :
    Scalar.Total text ds i j := by
  obtain ⟨_, decls, _, laws⟩ := h
  rw [read] at decls
  cases decls
  exact Scalar.total_iff.mp (laws _ pair)

end Source
