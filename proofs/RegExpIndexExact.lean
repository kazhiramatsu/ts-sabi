import RegExpIndexRead
import LengthComparison

namespace ECMA.RegExp.Index
open JSText

open Source.Scalar

def File.execute (f : File) (xs : Units) (start : JSNumber) : Reply :=
  f.matcher.tests xs f.moreCalls ⟨start,true⟩

def File.returned (f : File) (xs : Units) (start : JSNumber) : JSNumber :=
  (f.execute xs start).cell.lastIndex

def relation (strict : Bool) : Binary := if strict then .lt else .le

def File.post (f : File) (xs : Units) (out : JSNumber) : Bool :=
  (relation f.strictLower).numeric (.fromBig ((0 : Nat) : Int)) out &&
    (relation f.strictUpper).numeric out (.fromBig xs.length)

def File.decideAll (f : File) : Bool := !f.strictLower && !f.strictUpper

def File.findExact (f : File) : Option (Units × JSNumber) :=
  if f.decideAll then none else some ([],.ord 0)

def check (ts js : List Nat) (xs : Units) (start : JSNumber) : Option Bool := do
  _root_.guard (Valid xs)
  let f ← readPair ts js
  let out := f.execute xs start
  let .ok _ := out.result | none
  return f.post xs out.cell.lastIndex

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ xs : Units, Valid xs → ∀ start : JSNumber, start.Valid →
    ∃ b, (f.execute xs start).result = .ok b ∧ f.post xs (f.returned xs start) = true

variable {ts js : List Nat} {f : File}

theorem Corresponds.execution (pair : Corresponds ts js f) (xs : Units) (start : JSNumber) :
    (readTS ts).map (fun source => source.execute xs start) =
    (readJS js).map (fun target => target.execute xs start) := by
  rw [pair.1,pair.2]

theorem Corresponds.bounds (pair : Corresponds ts js f) (xs : Units) (start : JSNumber) :
    ∃ (i : Nat) (b : Bool), i ≤ xs.length ∧
      f.execute xs start = ⟨.ok b, ⟨.fromBig i,true⟩⟩ :=
  f.matcher.tests_bound xs f.moreCalls _ pair.active rfl

theorem File.post_exact (f : File) (xs : Units) (legal : Valid xs) (i : Nat)
    (le : i ≤ xs.length) :
    f.post xs (.fromBig i) =
      ((relation f.strictLower).natTest 0 i && (relation f.strictUpper).natTest i xs.length) := by
  have bound : xs.length ≤ 2^53 := Nat.le_of_lt legal
  have small := Nat.le_trans le bound
  rw [post, Binary.length_length 0 i (Nat.zero_le _) small,
    Binary.length_length i xs.length small bound]

theorem File.inclusive (f : File) (xs : Units) (legal : Valid xs)
    (accepted : f.decideAll = true) (i : Nat) (le : i ≤ xs.length) :
    f.post xs (.fromBig i) = true := by
  simp only [decideAll, Bool.and_eq_true, Bool.not_eq_true'] at accepted
  rw [f.post_exact xs legal i le, accepted.1, accepted.2]
  exact (Bool.and_eq_true ..).mpr ⟨decide_eq_true (Nat.zero_le _),decide_eq_true le⟩

theorem File.empty (f : File) : f.post [] (.fromBig ((0 : Nat) : Int)) = f.decideAll := by
  rw [f.post_exact [] (by decide) 0 (Nat.le_refl _)]
  unfold decideAll
  cases f.strictLower <;> cases f.strictUpper <;> decide

theorem Corresponds.checked (pair : Corresponds ts js f) (xs : Units) (legal : Valid xs)
    (start : JSNumber) : check ts js xs start = some (f.post xs (f.returned xs start)) := by
  obtain ⟨i,b,_,out⟩ := pair.bounds xs start
  simp [-JSText.Valid, check, _root_.guard, legal, readPair_iff.mpr pair, out, File.returned]

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ xs : Units, Valid xs → ∀ start : JSNumber, start.Valid →
      f.post xs (f.returned xs start) = true := by
  constructor
  · rintro ⟨g, other, h⟩ xs legal start num
    obtain rfl : g = f := Option.some.inj (other.1.symm.trans pair.1)
    obtain ⟨_,_,post⟩ := h xs legal start num
    exact post
  · intro h
    refine ⟨f,pair,?_⟩
    intro xs legal start num
    obtain ⟨_,b,_,out⟩ := pair.bounds xs start
    exact ⟨b, by rw [out], h xs legal start num⟩

theorem Corresponds.empty (pair : Corresponds ts js f) (start : JSNumber) :
    f.post [] (f.returned [] start) = f.decideAll := by
  obtain ⟨i,b,le,out⟩ := pair.bounds [] start
  obtain rfl := Nat.eq_zero_of_le_zero le
  rw [File.returned,out]
  exact f.empty

theorem decideAll_correct (parsed : readPair ts js = some f) :
    f.decideAll = true ↔ ProgramCorrect ts js := by
  have pair := readPair_iff.mp parsed
  rw [pair.correct]
  constructor
  · intro accepted xs legal start _
    obtain ⟨i,_,le,out⟩ := pair.bounds xs start
    rw [File.returned,out]
    exact f.inclusive xs legal accepted i le
  · intro h
    rw [← pair.empty (.ord 0)]
    exact h [] (by decide) (.ord 0) (by decide)

theorem proved_all (parsed : readPair ts js = some f) (accepted : f.decideAll = true) :
    ProgramCorrect ts js := (decideAll_correct parsed).mp accepted

theorem refuted_all (parsed : readPair ts js = some f) (rejected : f.decideAll = false) :
    ¬ ProgramCorrect ts js := by
  intro h
  rw [(decideAll_correct parsed).mpr h] at rejected
  contradiction


theorem program_iff :
    ProgramCorrect ts js ↔ ∀ xs : Units, Valid xs → ∀ start : JSNumber, start.Valid →
      check ts js xs start = some true := by
  constructor
  · rintro ⟨g, pair, h⟩ xs legal start num
    rw [pair.checked xs legal, pair.correct.mp ⟨g,pair,h⟩ xs legal start num]
  · intro h
    have empty := h [] (by decide) (.ord 0) (by decide)
    have parse : (readPair ts js).isSome = true := by
      cases eq : readPair ts js with
      | none => simp [check, eq, _root_.guard] at empty
      | some => rfl
    obtain ⟨g,parsed⟩ := Option.isSome_iff_exists.mp parse
    have pair := readPair_iff.mp parsed
    apply pair.correct.mpr
    intro xs legal start num
    exact Option.some.inj ((pair.checked xs legal start).symm.trans (h xs legal start num))

structure ShortestFailure (ts js : List Nat) (f : File) (xs : Units) (start : JSNumber) : Prop where
  empty : xs = []
  zero : start = .ord 0
  returned : f.returned xs start = .ord 0
  post : f.post xs (f.returned xs start) = false
  violates : check ts js xs start = some false
  shorter : ∀ ys : Units, ys.length < xs.length → ∀ n : JSNumber, n.Valid →
    check ts js ys n = some true

theorem exact_failure {xs : Units} {start : JSNumber} (parsed : readPair ts js = some f)
    (found : f.findExact = some (xs,start)) : ShortestFailure ts js f xs start := by
  have pair := readPair_iff.mp parsed
  unfold File.findExact at found
  split at found
  · contradiction
  · rename_i bad
    cases found
    have post := (pair.empty (.ord 0)).trans (Bool.not_eq_true _ ▸ bad)
    refine ⟨rfl,rfl,?_,post,?_,?_⟩
    · have zero : JSNumber.fromBig 0 = .ord 0 := by decide +kernel
      exact (f.matcher.tests_empty f.moreCalls _ pair.active rfl).trans zero
    · rw [pair.checked [] (by decide), post]
    · intro ys shorter
      exact False.elim (Nat.not_lt_zero _ shorter)

theorem ShortestFailure.refutes {xs : Units} {start : JSNumber}
    (bad : ShortestFailure ts js f xs start) : ¬ ProgramCorrect ts js := by
  intro h
  have ok := program_iff.mp h xs (by rw [bad.empty]; decide) start (by rw [bad.zero]; decide)
  rw [bad.violates] at ok
  contradiction

theorem decide_pair_iff :
    (readPair ts js).map File.decideAll = some true ↔ ProgramCorrect ts js := by
  constructor
  · intro h
    obtain ⟨g, parsed, accepted⟩ := Option.map_eq_some_iff.mp h
    exact proved_all parsed accepted
  · rintro ⟨g,pair,h⟩
    have parsed := readPair_iff.mpr pair
    exact Option.map_eq_some_iff.mpr
      ⟨g,parsed,(decideAll_correct parsed).mpr ⟨g,pair,h⟩⟩

end ECMA.RegExp.Index
