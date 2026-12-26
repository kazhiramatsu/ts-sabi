import RegExpPositionProgram

namespace ECMA.RegExp.Position
open JSText Index

/- Reuse the verified breadth-first comparison on raw UTF-16 strings.
   The first-position theorem and its exact binary64 representation hold
   for every input. The product must decide only the user's Boolean test. -/
def File.machine (f : File) : Pair :=
  match f.requirement with
  | .test c spec => compareQueries (c.query f.literal) (expected c spec f.unequal)
  | .index _ plan => positionPair f.literal plan f.unequal

def File.findExact (f : File) : Option Units := f.machine.findExact

def File.decideAll (f : File) : Bool := f.findExact.isNone

theorem File.fails_iff (f : File) (xs : Units) :
    f.machine.Fails xs ↔ f.actual xs ≠ f.wanted xs := by
  unfold machine actual wanted returned
  cases f.requirement with
  | test c spec => simp only [compare_iff,c.observed]
  | index method plan => exact position_pair_iff f.literal plan f.method method f.unequal xs

variable {ts js : Codes} {f : File} {xs : Units}

theorem exact_none_iff (parsed : readPair ts js = some f) :
    f.findExact = none ↔ ProgramCorrect ts js := by
  rw [File.findExact,Pair.none_iff,(readPair_iff.mp parsed).correct]
  simp only [File.fails_iff,Decidable.not_not]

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

structure ShortestFailure (ts js : Codes) (f : File) (xs : Units) : Prop where
  legal : Valid xs
  different : f.actual xs ≠ f.wanted xs
  earliest : f.literal.Returns xs (f.returned xs)
  converted : (f.number xs).toBig? = some (f.returned xs)
  post : f.post xs (f.number xs) = false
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
  rw [← File.findExact,found] at proof
  have legal : Valid xs := proof.1
  have different := (f.fails_iff xs).mp proof.2.1
  have post : f.post xs (f.number xs) = false :=
    Bool.eq_false_iff.mpr (fun ok => different ((f.post_iff xs legal).mp ok))
  refine ⟨legal,different,f.earliest xs,f.converted xs legal,post,?_,?_⟩
  · simp [-JSText.Valid,check,_root_.guard,legal,parsed,post]
  intro ys lt
  have valid : Valid ys := Nat.lt_trans lt legal
  apply ((readPair_iff.mp parsed).check_iff ys valid).mpr
  apply Classical.byContradiction
  intro ne
  exact Nat.not_le.mpr lt (proof.2.2 ys ((f.fails_iff ys).mpr ne))

theorem decide_pair_iff :
    (readPair ts js).map File.decideAll = some true ↔ ProgramCorrect ts js := by
  constructor
  · intro h
    obtain ⟨g,parsed,accepted⟩ := Option.map_eq_some_iff.mp h
    exact proved_all parsed accepted
  · intro correct
    obtain ⟨g,pair,h⟩ := correct
    have parsed := readPair_iff.mpr pair
    exact Option.map_eq_some_iff.mpr
      ⟨g,parsed,(decideAll_correct parsed).mpr ⟨g,pair,h⟩⟩

theorem failure_pair (found : (readPair ts js).bind File.findExact = some xs) :
    ∃ g, readPair ts js = some g ∧ ShortestFailure ts js g xs := by
  obtain ⟨g,parsed,bad⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨g,parsed,exact_failure parsed bad⟩

end ECMA.RegExp.Position
