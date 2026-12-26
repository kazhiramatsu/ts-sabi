import RegExpPositionRead

namespace ECMA.RegExp.Position
open JSText Index

def File.atStart (f : File) : Bool :=
  match f.requirement with
  | .test c _ => c.atStart
  | .index _ _ => false

def File.returned (f : File) (xs : Units) : Int := f.literal.index f.method xs

def File.number (f : File) (xs : Units) : JSNumber := .fromBig (f.returned xs)

def File.other (f : File) (xs : Units) : Option Int :=
  match f.requirement with
  | .test _ _ => none
  | .index method plan => some ((f.literal.withPlan plan).index method xs)

def File.actual (f : File) (xs : Units) : Bool :=
  match f.requirement with
  | .test c _ => c.observe (f.returned xs)
  | .index method plan => decide (f.returned xs = (f.literal.withPlan plan).index method xs)

def expected (condition : Condition) (spec : Query) (unequal : Bool) : Query :=
  { spec with negated := spec.negated != (condition.inverted != unequal) }

def File.wanted (f : File) (xs : Units) : Bool :=
  match f.requirement with
  | .test c spec => (expected c spec f.unequal).test xs
  | .index _ _ => !f.unequal

def File.post (f : File) (xs : Units) (out : JSNumber) : Bool :=
  match f.requirement with
  | .test c spec => (c.numeric out == spec.test xs) != f.unequal
  | .index method plan =>
      out.eq (.fromBig ((f.literal.withPlan plan).index method xs)) != f.unequal

def File.CorrectAt (f : File) (xs : Units) : Prop :=
  f.literal.Returns xs (f.returned xs) ∧
  (f.number xs).toBig? = some (f.returned xs) ∧
  f.post xs (f.number xs) = true

def ProgramCorrect (ts js : Codes) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ xs, Valid xs → f.CorrectAt xs

def check (ts js : Codes) (xs : Units) : Option Bool := do
  _root_.guard (Valid xs)
  let f ← readPair ts js
  return f.post xs (f.number xs)

theorem File.earliest (f : File) (xs : Units) : f.literal.Returns xs (f.returned xs) :=
  f.literal.returns f.method xs

theorem File.converted (f : File) (xs : Units) (legal : Valid xs) :
    (f.number xs).toBig? = some (f.returned xs) :=
  f.literal.exact_number f.method xs legal

theorem File.observation (f : File) (xs : Units) :
    f.actual xs = match f.other xs with
      | some target => decide (f.returned xs = target)
      | none => if f.atStart then decide (f.returned xs = 0) else decide (0 ≤ f.returned xs) := by
  unfold actual other atStart
  cases f.requirement <;> rfl

theorem File.other_earliest {f : File} {xs : Units} {i : Int}
    (other : f.other xs = some i) :
    ∃ method plan, f.requirement = .index method plan ∧
      (f.literal.withPlan plan).Returns xs i := by
  unfold File.other at other
  cases h : f.requirement with
  | test => rw [h] at other; contradiction
  | index method plan =>
      rw [h] at other
      obtain rfl := Option.some.inj other
      exact ⟨method,plan,rfl,(f.literal.withPlan plan).returns method xs⟩

theorem File.post_iff (f : File) (xs : Units) (legal : Valid xs) :
    f.post xs (f.number xs) = true ↔ f.actual xs = f.wanted xs := by
  unfold post number actual wanted returned
  cases f.requirement with
  | test c spec =>
      simp only [expected,Query.test,c.exact f.literal f.method xs legal]
      cases c.observe (f.literal.index f.method xs) <;>
        cases c.inverted <;> cases f.unequal <;>
        cases spec.pattern.testWith spec.unicode spec.multiline (Case.input spec.project xs) <;>
        cases spec.negated <;> decide
  | index method plan =>
      simp only [Literal.index_eq _ _ _ _ _ legal]
      cases f.unequal <;> simp

theorem File.correct_iff (f : File) (xs : Units) (legal : Valid xs) :
    f.CorrectAt xs ↔ f.actual xs = f.wanted xs := by
  rw [CorrectAt,and_iff_right (f.earliest xs),and_iff_right (f.converted xs legal),
    post_iff _ _ legal]

variable {ts js : Codes} {f : File}

theorem Corresponds.execution (pair : Corresponds ts js f) (xs : Units) :
    (readTS ts).map (fun source => source.number xs) =
    (readJS js).map (fun target => target.number xs) := by
  rw [pair.1,pair.2]

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ xs : Units, Valid xs → f.actual xs = f.wanted xs := by
  constructor
  · rintro ⟨g,other,h⟩ xs legal
    obtain rfl : g = f := Option.some.inj (other.1.symm.trans pair.1)
    exact (g.correct_iff xs legal).mp (h xs legal)
  · intro h
    exact ⟨f,pair,fun xs legal => (f.correct_iff xs legal).mpr (h xs legal)⟩

theorem Corresponds.check_iff (pair : Corresponds ts js f) (xs : Units) (legal : Valid xs) :
    check ts js xs = some true ↔ f.actual xs = f.wanted xs := by
  simp [-JSText.Valid,check,_root_.guard,legal,readPair_iff.mpr pair,f.post_iff xs legal]

theorem program_iff :
    ProgramCorrect ts js ↔ ∀ xs : Units, Valid xs → check ts js xs = some true := by
  constructor
  · rintro ⟨g,pair,h⟩ xs legal
    exact (pair.check_iff xs legal).mpr ((g.correct_iff xs legal).mp (h xs legal))
  · intro accepted
    have empty := accepted [] (by decide)
    have parse : (readPair ts js).isSome = true := by
      cases h : readPair ts js <;> simp [check,h,_root_.guard] at empty ⊢
    obtain ⟨file,parsed⟩ := Option.isSome_iff_exists.mp parse
    have pair := readPair_iff.mp parsed
    exact pair.correct.mpr fun xs legal => (pair.check_iff xs legal).mp (accepted xs legal)

end ECMA.RegExp.Position
