import ObjectEnumRead
import ObjectEnumEraseRead

/- Both enum modes expose the same certificate API. The two source
   grammars have different declaration keywords. If the ordinary pair
   does not parse, the entire pair must pass the erasure reader. -/
namespace ECMA.Objects.EnumMode

abbrev Observation := Locals.Observation

inductive File where
  | ordinary (file : Enums.File)
  | erased (file : Enums.Erased.File)
  deriving DecidableEq

def File.name : File → Ident
  | .ordinary f => f.name
  | .erased f => f.name

def File.verify : File → Bool
  | .ordinary f => f.verify
  | .erased f => f.verify

def File.supported : File → Bool
  | .ordinary f => f.supported
  | .erased _ => true

def File.counterexample : File → Option Observation
  | .ordinary f => f.counterexample
  | .erased f => f.counterexample

def readPair (ts js : List Nat) : Option File :=
  match Enums.readPair ts js with
  | some f => some (.ordinary f)
  | none => (Enums.Erased.readPair ts js).map .erased

def Corresponds (ts js : List Nat) : File → Prop
  | .ordinary f => Enums.Corresponds ts js f
  | .erased f => Enums.readPair ts js = none ∧ Enums.Erased.Corresponds ts js f

def check (ts js : List Nat) := (readPair ts js).any File.verify

def ProgramCorrect (ts js : List Nat) : Prop :=
  if (Enums.readPair ts js).isSome then Enums.ProgramCorrect ts js
  else Enums.Erased.ProgramCorrect ts js

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  match f with
  | .ordinary g => Enums.Counterexample ts js g o
  | .erased g => Enums.Erased.Counterexample ts js g o

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  cases f <;> cases h : Enums.readPair ts js <;>
    simp [readPair, Corresponds, ← Enums.readPair_iff, ← Enums.Erased.readPair_iff, h]

theorem Corresponds.supported (pair : Corresponds ts js f) : f.supported = true := by
  cases f with
  | ordinary g => exact Enums.Corresponds.supported pair
  | erased => rfl

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  cases h : Enums.readPair ts js with
  | some g =>
    simp [ProgramCorrect, check, readPair, h, ← Enums.program_iff, Enums.check, File.verify]
  | none =>
    cases emitted : Enums.Erased.readPair ts js <;>
      simp [ProgramCorrect, check, readPair, h, ← Enums.Erased.program_iff,
        Enums.Erased.check, emitted, File.verify]

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js := by
  apply program_iff.mp
  simp [check, readPair_iff.mpr pair, verified]

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  cases f with
  | ordinary => exact Enums.Corresponds.exposes pair hit
  | erased => exact Enums.Erased.Corresponds.exposes pair.2 hit

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  cases f with
  | ordinary g =>
    have matched : Enums.Corresponds ts js g := pair
    simp only [ProgramCorrect, Enums.readPair_iff.mpr matched, Option.isSome_some, ↓reduceIte]
    exact matched.refuted hit
  | erased g =>
    have matched : Enums.Erased.Corresponds ts js g := pair.2
    simp [ProgramCorrect, pair.1]
    exact matched.refuted hit

end ECMA.Objects.EnumMode
