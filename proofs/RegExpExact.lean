import RegExpRead

namespace ECMA.RegExp
open JSText

def File.expected (f : File) : Query :=
  { f.spec with negated := f.spec.negated != f.unequal }

def File.returned (f : File) (xs : Units) : Bool := f.body.test xs

def File.wanted (f : File) (xs : Units) : Bool := f.expected.test xs

def File.judge (f : File) (xs : Units) : Bool := f.returned xs == f.wanted xs

def File.Post (f : File) (xs : Units) (out : Bool) : Prop :=
  ∃ required, f.spec.Executes xs required ∧ (out = required ↔ f.unequal = false)

def File.machine (f : File) : Pair := compareQueries f.body f.expected

def File.findExact (f : File) : Option Units := f.machine.findExact

def File.decideAll (f : File) : Bool := f.findExact.isNone

def check (ts js : List Nat) (xs : Units) : Option Bool := do
  _root_.guard (Valid xs)
  return (← readPair ts js).judge xs

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ xs : Units, Valid xs →
    ∃ out, f.body.Executes xs out ∧ f.Post xs out

variable {ts js : List Nat} {f : File} {xs : Units}

theorem File.post_iff (f : File) (xs : Units) (out : Bool) :
    f.Post xs out ↔ out = f.wanted xs := by
  simp only [Post, Query.executes, wanted, expected, Query.test]
  cases out <;> cases f.spec.negated <;> cases f.unequal <;>
    cases f.spec.pattern.testWith f.spec.unicode f.spec.multiline (Case.input f.spec.project xs) <;> decide

theorem File.judge_iff (f : File) (xs : Units) :
    f.judge xs = true ↔ ∃ out, f.body.Executes xs out ∧ f.Post xs out := by
  simp [judge, returned, post_iff, Query.executes]

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ xs : Units, Valid xs → f.judge xs = true := by
  constructor
  · rintro ⟨g, other, proof⟩ ys legal
    obtain rfl : g = f := Option.some.inj (other.1.symm.trans pair.1)
    exact (g.judge_iff ys).mpr (proof ys legal)
  · intro proof
    exact ⟨f, pair, fun ys legal => (f.judge_iff ys).mp (proof ys legal)⟩

theorem Corresponds.execution (pair : Corresponds ts js f) (xs : Units) (out : Bool) :
    (∃ source, readTS ts = some source ∧ source.body.Executes xs out) ↔
      (readJS js).map (fun target => target.returned xs) = some out := by
  simp [pair.1, pair.2, Query.executes, File.returned]

theorem program_iff :
    ProgramCorrect ts js ↔ ∀ xs : Units, Valid xs → check ts js xs = some true := by
  constructor
  · rintro ⟨file, pair, proof⟩ ys legal
    have ok := pair.correct.mp ⟨file, pair, proof⟩ ys legal
    simp [-JSText.Valid, check, readPair_iff.mpr pair, _root_.guard, ok, legal]
  · intro accepted
    have empty := accepted [] (by decide)
    have parse : (readPair ts js).isSome = true := by
      cases h : readPair ts js <;> simp [check, h, _root_.guard] at empty ⊢
    obtain ⟨file, parsed⟩ := Option.isSome_iff_exists.mp parse
    apply (readPair_iff.mp parsed).correct.mpr
    intro ys legal
    simpa [-JSText.Valid, check, parsed, _root_.guard, legal] using accepted ys legal

theorem exact_none_iff (parsed : readPair ts js = some f) :
    f.findExact = none ↔ ProgramCorrect ts js := by
  rw [File.findExact, Pair.none_iff, (readPair_iff.mp parsed).correct]
  simp only [File.machine, compare_iff, Decidable.not_not, File.judge, beq_iff_eq,
    File.returned, File.wanted]

theorem decideAll_correct (parsed : readPair ts js = some f) :
    f.decideAll = true ↔ ProgramCorrect ts js := by
  rw [File.decideAll, Option.isNone_iff_eq_none]
  exact exact_none_iff parsed

theorem proved_all (parsed : readPair ts js = some f) (accepted : f.decideAll = true) :
    ProgramCorrect ts js := (decideAll_correct parsed).mp accepted

theorem refuted_all (parsed : readPair ts js = some f) (failed : f.decideAll = false) :
    ¬ ProgramCorrect ts js := by
  intro correct
  rw [(decideAll_correct parsed).mpr correct] at failed
  contradiction

structure ShortestFailure (ts js : List Nat) (f : File) (xs : Units) : Prop where
  legal : Valid xs
  different : f.returned xs ≠ f.wanted xs
  execute : f.body.Executes xs (f.returned xs)
  post : ¬ f.Post xs (f.returned xs)
  violates : check ts js xs = some false
  shorter : ∀ ys : Units, ys.length < xs.length → check ts js ys = some true

theorem ShortestFailure.refutes (bad : ShortestFailure ts js f xs) :
    ¬ ProgramCorrect ts js := by
  intro h
  have result := program_iff.mp h xs bad.legal
  rw [bad.violates] at result
  contradiction

theorem exact_failure (parsed : readPair ts js = some f) (found : f.findExact = some xs) :
    ShortestFailure ts js f xs := by
  have proof := f.machine.exact_result
  rw [← File.findExact, found] at proof
  have legal : Valid xs := proof.1
  have different : f.returned xs ≠ f.wanted xs := (compare_iff ..).mp proof.2.1
  refine ⟨legal, different, (Query.executes ..).mpr rfl,
    fun h => different ((f.post_iff ..).mp h), ?_, ?_⟩
  · simp [-JSText.Valid, check, _root_.guard, legal, parsed, File.judge, beq_eq_false_iff_ne.mpr different]
  intro ys lt
  have valid : Valid ys := Nat.lt_trans lt legal
  have agree : f.returned ys = f.wanted ys := by
    apply Classical.byContradiction
    intro ne
    have mismatch : f.machine.Fails ys := (compare_iff ..).mpr ne
    exact Nat.not_le.mpr lt (proof.2.2 ys mismatch)
  simp [-JSText.Valid, check, _root_.guard, valid, parsed, File.judge, agree]


/- These entry points let a certificate reduce the pair check, decision
   and witness together, without elaborating a copy of a large AST. -/
theorem decide_pair_iff :
    (readPair ts js).map File.decideAll = some true ↔ ProgramCorrect ts js := by
  constructor
  · intro h
    obtain ⟨g, parsed, accepted⟩ := Option.map_eq_some_iff.mp h
    exact proved_all parsed accepted
  · intro correct
    obtain ⟨g, pair, h⟩ := correct
    have parsed := readPair_iff.mpr pair
    exact Option.map_eq_some_iff.mpr
      ⟨g, parsed, (decideAll_correct parsed).mpr ⟨g, pair, h⟩⟩

theorem failure_pair (found : (readPair ts js).bind File.findExact = some xs) :
    ∃ g, readPair ts js = some g ∧ ShortestFailure ts js g xs := by
  obtain ⟨g, parsed, bad⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨g, parsed, exact_failure parsed bad⟩

end ECMA.RegExp
