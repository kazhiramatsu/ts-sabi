import Equivalence

/- Connect a proof about lowered terms to both source interpreters. The
   proof can compare their values because each interpreter is already
   known to return successfully on the whole common input domain. -/
namespace Source.Comparison
open Coverage Scalar Primitive

variable {a b : Version} {i j k l : Nat} {ps qs : List Kind} {r s : Kind}
    {args : List Datum} {α : Type} {x y : Term α}

def ResultEqual (a b : Version) (i k : Nat) (args : List Datum) : Prop :=
  ∀ v w, invoke a.text a.ds i args = some (.ok v) →
    invoke b.text b.ds k args = some (.ok w) → v = w

theorem same_functions (va : Verified a) (vb : Verified b)
    (left : Task.pair i j ∈ tasks a.ds) (right : Task.pair k l ∈ tasks b.ds)
    (one : signatureOf a.text a.ds i = some (ps, r))
    (two : signatureOf b.text b.ds k = some (ps, r))
    (law : All ps (ResultEqual a b i k)) : Same a b (.pair i j) (.pair k l) := by
  obtain ⟨_, _, sig, _, _, first⟩ := va.1.results va.2 left
  obtain ⟨_, _, sig', _, _, second⟩ := vb.1.results vb.2 right
  rw [one] at sig
  rw [two] at sig'
  cases sig
  cases sig'
  refine ⟨ps, r, one, two, ?_⟩
  intro inputs valid
  obtain ⟨v, ret, _⟩ := first _ valid
  obtain ⟨w, ret', _⟩ := second _ valid
  rw [ret.1, ret'.1, (all_iff _ _).mp law _ valid v w ret.1 ret'.1]

theorem of_values (box : α → Datum)
    (left : invoke a.text a.ds i args = some (x.execute.map box))
    (right : invoke b.text b.ds k args = some (y.execute.map box))
    (eq : x.out.value = y.out.value) : ResultEqual a b i k args := by
  intro v w hv hw
  rw [left, Term.execute, Outcome.observe] at hv
  rw [right, Term.execute, Outcome.observe] at hw
  cases h : x.out.ok <;> simp [h, Except.map] at hv
  cases h' : y.out.ok <;> simp [h', Except.map] at hw
  rw [← hv, ← hw, eq]

def Difference (a b : Version) (i k : Nat) (args : List Datum) : Prop :=
  ∃ ps r, signatureOf a.text a.ds i = some (ps, r) ∧
    signatureOf b.text b.ds k = some (ps, r) ∧ Inputs ps args ∧
    ∃ v w, invoke a.text a.ds i args = some (.ok v) ∧
      invoke b.text b.ds k args = some (.ok w) ∧ v ≠ w

theorem difference (box : α → Datum)
    (one : signatureOf a.text a.ds i = some (ps, r))
    (two : signatureOf b.text b.ds k = some (ps, r))
    (valid : Inputs ps args)
    (left : invoke a.text a.ds i args = some (x.execute.map box))
    (right : invoke b.text b.ds k args = some (y.execute.map box))
    (ok : x.out.ok = true ∧ y.out.ok = true)
    (unequal : box x.out.value ≠ box y.out.value) : Difference a b i k args := by
  refine ⟨ps, r, one, two, valid, _, _, ?_, ?_, unequal⟩
  · rw [left, Term.execute, Outcome.observe, ite_eq_left ok.1]
    rfl
  · rw [right, Term.execute, Outcome.observe, ite_eq_left ok.2]
    rfl

theorem Difference.refutes (d : Difference a b i k args) :
    ¬ Same a b (.pair i j) (.pair k l) := by
  obtain ⟨_, _, sig, _, valid, v, w, first, second, ne⟩ := d
  rintro ⟨_, _, one, _, agree⟩
  rw [one] at sig
  cases sig
  have eq := agree _ valid
  rw [first, second] at eq
  cases eq
  exact ne rfl

theorem different_signatures
    (one : signatureOf a.text a.ds i = some (ps, r))
    (two : signatureOf b.text b.ds k = some (qs, s))
    (different : (ps, r) ≠ (qs, s)) : ¬ Same a b (.pair i j) (.pair k l) := by
  rintro ⟨_, _, x, y, _⟩
  exact different ((Option.some.inj (one.symm.trans x)).trans (Option.some.inj (y.symm.trans two)))

theorem guards {p q : Predicate}
    (left : predicate a.text a.ds i = some p) (right : predicate b.text b.ds k = some q) :
    Same a b (.guard i) (.guard k) ↔ guardCheck p q = true := by
  rw [guard_check]
  constructor
  · rintro ⟨_, _, one, two, eq⟩
    rw [left] at one
    rw [right] at two
    cases one
    cases two
    exact eq
  · exact fun eq => ⟨p, q, left, right, eq⟩

-- None distinguishes an input outside the predicate's declared domain
-- from an accepted input for which it actually returns false.
def observation (p : Predicate) (a : Atom) : Option Bool :=
  if (members p.domain).contains a then some (eval a p.body) else none

theorem observed (p : Predicate) (x : Atom) (b : Bool) :
    observation p x = some b ↔ accepts p.domain x ∧ eval x p.body = b := by
  simp [observation, members_spec]

theorem guard_observation (p q : Predicate) :
    SameGuard p q ↔ ∀ x, observation p x = observation q x := by
  constructor
  · rintro ⟨domain, law⟩ x
    by_cases h : accepts p.domain x
    · exact ((observed _ _ _).mpr ⟨h, law _ h⟩).trans
        ((observed _ _ _).mpr ⟨(domain x).mp h, rfl⟩).symm
    · have absent := mt (domain x).mpr h
      simp [observation, members_spec, h, absent]
  · intro h
    have forward (x : Atom) (valid : accepts p.domain x) :=
      (observed q x _).mp ((h x).symm.trans ((observed p x _).mpr ⟨valid, rfl⟩))
    refine ⟨fun x => ⟨fun ok => (forward x ok).1, ?_⟩, fun x ok => (forward x ok).2.symm⟩
    intro ok
    exact ((observed p x _).mp ((h x).trans ((observed q x _).mpr ⟨ok, rfl⟩))).1

theorem guard_difference {p q : Predicate} (x : Atom)
    (left : predicate a.text a.ds i = some p) (right : predicate b.text b.ds k = some q)
    (ne : observation p x ≠ observation q x) : ¬ Same a b (.guard i) (.guard k) :=
  fun eq => ne ((guard_observation p q).mp ((guard_check p q).mp
    ((guards left right).mp eq)) x)

end Source.Comparison
