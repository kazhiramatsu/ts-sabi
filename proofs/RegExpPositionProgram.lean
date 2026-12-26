import RegExpPositionRead

namespace ECMA.RegExp.Position
open JSText Index

def File.atStart (f : File) := f.condition.atStart

def File.returned (f : File) (xs : Units) : Int := f.literal.index f.method xs

def File.number (f : File) (xs : Units) : JSNumber := .fromBig (f.returned xs)

def File.actual (f : File) (xs : Units) : Bool := f.condition.observe (f.returned xs)

def File.expected (f : File) : Query :=
  { f.spec with negated := f.spec.negated != (f.condition.inverted != f.unequal) }

def File.wanted (f : File) (xs : Units) : Bool := f.expected.test xs

def File.post (f : File) (xs : Units) (out : JSNumber) : Bool :=
  (f.condition.numeric out == f.spec.test xs) != f.unequal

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
    f.actual xs = if f.atStart then decide (f.returned xs = 0) else decide (0 ≤ f.returned xs) := rfl

theorem File.observed (f : File) (xs : Units) :
    f.actual xs = (f.condition.query f.literal).test xs :=
  f.condition.observed f.literal f.method xs

theorem File.post_iff (f : File) (xs : Units) (legal : Valid xs) :
    f.post xs (f.number xs) = true ↔ f.actual xs = f.wanted xs := by
  simp only [post,number,actual,returned,wanted,expected,Query.test,
    f.condition.exact f.literal f.method xs legal]
  cases f.condition.observe (f.literal.index f.method xs) <;>
    cases f.condition.inverted <;> cases f.unequal <;>
    cases f.spec.pattern.testWith f.spec.unicode f.spec.multiline xs <;>
    cases f.spec.negated <;> decide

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
