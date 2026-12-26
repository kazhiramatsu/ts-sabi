import Refinement

namespace Source.Comparison
open Coverage Scalar

def CoversOld (a b : Version) (links : List Link) : Prop :=
  (∀ t ∈ tasks a.ds, ∃ p ∈ links, p.oldTask = t) ∧
  ∀ p ∈ links, Named a p.oldTask p.name ∧ Named b p.newTask p.name

instance (a b : Version) (links : List Link) : Decidable (CoversOld a b links) := by
  unfold CoversOld
  infer_instance

def Retentions (a b : Version) : List Link → Prop
  | [] => True
  | p :: ps => Retains a b p.oldTask p.newTask ∧ Retentions a b ps

variable {a b : Version} {links : List Link} {i j k l : Nat} {ps qs : List Kind} {r s : Kind}
    {args : List Datum} {x : Datum} {first second : Term Bool}

theorem retentions_iff : Retentions a b links ↔ ∀ p ∈ links, Retains a b p.oldTask p.newTask := by
  induction links with
  | nil => simp [Retentions]
  | cons _ _ ih => simp [Retentions, ih]

theorem refines_iff (va : Verified a) (vb : Verified b) (coverage : CoversOld a b links) :
    Refines b.text a.text ↔ Retentions a b links := by
  obtain ⟨left, paired⟩ := coverage
  rw [retentions_iff]
  constructor
  · intro h p member
    exact h.retains va.2 vb.2 (paired _ member).1 (paired _ member).2
  · intro proved
    refine ⟨_, _, va, vb, ?_⟩
    intro name t named
    obtain ⟨p, hp, rfl⟩ := left _ named.1
    obtain ⟨old, new⟩ := paired _ hp
    exact ⟨_, name_unique va old named ▸ new, proved p hp⟩

theorem changed_signature
    (one : signatureOf a.text a.ds i = some (ps, r))
    (two : signatureOf b.text b.ds k = some (qs, s))
    (different : (ps, r) ≠ (qs, s)) : ¬ Retains a b (.pair i j) (.pair k l) := by
  rintro ⟨_, _, t, u, _⟩
  exact different ((Option.some.inj (one.symm.trans t)).trans (Option.some.inj (u.symm.trans two)))

-- Generate a single telescope over the arguments followed by the
-- candidate. Both postconditions receive exactly the same values.
def PostImplies (a b : Version) (j l : Nat) (vs : List Datum) : Prop :=
  invoke b.text b.ds l vs = some (.ok (.bool true)) →
    invoke a.text a.ds j vs = some (.ok (.bool true))

theorem retains_functions
    (one : signatureOf a.text a.ds i = some (ps, r))
    (two : signatureOf b.text b.ds k = some (ps, r))
    (law : All (ps ++ [r]) (PostImplies a b j l)) :
    Retains a b (.pair i j) (.pair k l) :=
  ⟨_, _, one, two, fun _ valid _ typed => (all_iff _ _).mp law _ (valid.append typed)⟩

theorem of_postconditions
    (old : invoke a.text a.ds j args = some (first.execute.map Datum.bool))
    (new : invoke b.text b.ds l args = some (second.execute.map Datum.bool))
    (law : (second.out.ok = true ∧ second.out.value = true) →
      first.out.ok = true ∧ first.out.value = true) : PostImplies a b j l args := by
  unfold PostImplies
  rw [old, new, Term.execute, Term.execute, Outcome.observe, Outcome.observe]
  cases h : first.out.ok <;> cases g : second.out.ok <;>
    simp [h, g, Except.map] at law ⊢ <;> exact law

inductive Rejection where
  | no
  | fault (cause : Fault)

def Rejection.observed : Rejection → Except Fault Bool
  | .no => .ok false
  | .fault cause => .error cause

def Rejection.check (t : Term Bool) : Rejection → Bool
  | .no => t.out.ok && !t.out.value
  | .fault cause => t.out.failure == some cause

theorem Rejection.checked {t : Term Bool} {why : Rejection} :
    why.check t = true ↔ t.execute = why.observed := by
  cases why with
  | no =>
    cases h : t.out.ok <;> cases h' : t.out.value <;>
      simp [check, observed, Term.execute, Outcome.observe, h, h']
  | fault f =>
    simp [check, observed, Term.execute, Outcome.observe_error]

def ContractGap (a b : Version) (i j k l : Nat) (args : List Datum) (x : Datum)
    (reason : Rejection) : Prop :=
  ∃ ps r, signatureOf a.text a.ds i = some (ps, r) ∧
    signatureOf b.text b.ds k = some (ps, r) ∧ Inputs ps args ∧ Inputs [r] [x] ∧
    Allows b.text b.ds l args x ∧
    invoke a.text a.ds j (args ++ [x]) = some (reason.observed.map Datum.bool)

variable {why : Rejection}

theorem contract_gap
    (one : signatureOf a.text a.ds i = some (ps, r))
    (two : signatureOf b.text b.ds k = some (ps, r))
    (valid : Inputs ps args) (typed : Inputs [r] [x])
    (old : invoke a.text a.ds j (args ++ [x]) = some (first.execute.map Datum.bool))
    (new : invoke b.text b.ds l (args ++ [x]) = some (second.execute.map Datum.bool))
    (previous : why.check first = true)
    (accepted : second.out.ok = true ∧ second.out.value = true) :
    ContractGap a b i j k l args x why :=
  ⟨_, _, one, two, valid, typed, (allows_iff new).mpr accepted, (Rejection.checked.mp previous) ▸ old⟩

theorem ContractGap.rejected (gap : ContractGap a b i j k l args x why) :
    ¬ Allows a.text a.ds j args x := by
  obtain ⟨_, _, _, _, _, _, _, before⟩ := gap
  unfold Allows
  rw [before]
  cases why <;> intro h <;> cases h

theorem ContractGap.refutes (gap : ContractGap a b i j k l args x why) :
    ¬ Retains a b (.pair i j) (.pair k l) := by
  have rejected := gap.rejected
  obtain ⟨_, _, sig, _, valid, typed, accepted, _⟩ := gap
  rintro ⟨_, _, old, _, law⟩
  rw [old] at sig
  cases sig
  exact rejected (law _ valid _ typed accepted)

end Source.Comparison
