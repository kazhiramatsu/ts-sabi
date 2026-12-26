import TotalSpecification

/- A specification may fail on an enormous candidate. Keep the whole
   argument list existential so neither extraction nor proof checking
   has to materialize a concrete witness. -/
namespace Source.Scalar

variable {text : List Nat} {ds : List Coverage.Decl} {i j : Nat}
  {ps : List Kind} {k : Kind} {args : List Datum} {f : Fault}

def HasPostFault (text : List Nat) (ds : List Coverage.Decl) (j : Nat) (f : Fault) :=
  ∃ args, PostFault text ds j args f

theorem HasPostFault.refutes (bad : HasPostFault text ds j f) : ¬ TotalPost text ds j := by
  obtain ⟨_, h⟩ := bad
  exact h.refutes

theorem Inputs.uncons (h : Inputs (k :: ps) args) :
    ∃ v rest, args = v :: rest ∧ Inputs [k] [v] ∧ Inputs ps rest := by
  cases h <;> refine ⟨_, _, rfl, ?_, by assumption⟩ <;> constructor <;>
    first | assumption | exact .nil

theorem Inputs.candidate (h : Inputs (ps ++ [k]) args) :
    ∃ xs v, args = xs ++ [v] ∧ Inputs ps xs ∧ Inputs [k] [v] := by
  induction ps generalizing args with
  | nil =>
    obtain ⟨v, rest, rfl, valid, tail⟩ := h.uncons
    cases tail
    exact ⟨[], v, rfl, .nil, valid⟩
  | cons p ps ih =>
    obtain ⟨v, rest, rfl, valid, tail⟩ := h.uncons
    obtain ⟨xs, w, rfl, inputs, output⟩ := ih tail
    exact ⟨v :: xs, w, rfl, valid.append inputs, output⟩

-- Exhibit both the actual output and the candidate on the very same
-- inputs, including their membership in the declared return domain.
theorem HasPostFault.different (bad : HasPostFault text ds j f)
    (typed : TypedTotal text ds i j)
    (sig : signatureOf text ds i = some (ps, k)) :
    ∃ xs actual candidate, Inputs ps xs ∧ Inputs [k] [actual] ∧ Inputs [k] [candidate] ∧
      Returns text ds i j xs actual ∧ PostFault text ds j (xs ++ [candidate]) f ∧
      actual ≠ candidate := by
  obtain ⟨args, qs, spec, valid, fault⟩ := bad
  obtain ⟨_, _, body, post, _, law⟩ := typed
  rw [sig] at body
  cases body
  rw [post] at spec
  cases spec
  obtain ⟨xs, candidate, rfl, inputs, output⟩ := valid.candidate
  obtain ⟨actual, returned, domain, _⟩ := law _ inputs
  refine ⟨xs, actual, candidate, inputs, domain, output, returned, ⟨_, post, valid, fault⟩, ?_⟩
  intro eq
  have ok := returned.2
  rw [eq, fault] at ok
  cases ok

end Source.Scalar
