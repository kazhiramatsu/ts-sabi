import VarianceRead

namespace Source.Variance

def ProgramCorrect (text : List Nat) : Prop :=
  ∃ f, Corresponds text f ∧ ∀ d ∈ f.declarations, d.Correct

def CorrectAt (text : List Nat) (f : File) (i : Nat) : Prop :=
  Corresponds text f ∧ ∃ d, f.declarations[i]? = some d ∧
    f.names[i]? = some d.name ∧ d.Correct

def CounterexampleAt (text : List Nat) (f : File) (i : Nat) (w : Witness) : Prop :=
  Corresponds text f ∧ ∃ d, f.declarations[i]? = some d ∧
    f.names[i]? = some w.name ∧ w.Replays d

variable {text : List Nat} {f : File} {i : Nat} {w : Witness}

theorem Corresponds.correctAt (h : Corresponds text f) (ok : f.verdicts[i]? = some none) :
    CorrectAt text f i := by
  rw [File.verdicts, List.getElem?_map] at ok
  obtain ⟨d,at_i,proved⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨h,d,at_i,by simp [File.names,at_i],d.proves (h.scoped (List.mem_of_getElem? at_i)) proved⟩

theorem Corresponds.exposesAt (h : Corresponds text f)
    (bad : f.verdicts[i]? = some (some w)) : CounterexampleAt text f i w := by
  rw [File.verdicts, List.getElem?_map] at bad
  obtain ⟨d,at_i,failed⟩ := Option.map_eq_some_iff.mp bad
  have witness := d.exposes (h.scoped (List.mem_of_getElem? at_i)) failed
  exact ⟨h,d,at_i,by simp [File.names,at_i,witness.1],witness⟩

theorem Corresponds.refutedAt (h : Corresponds text f)
    (bad : f.verdicts[i]? = some (some w)) : ¬CorrectAt text f i := by
  obtain ⟨_,d,at_i,_,replay⟩ := h.exposesAt bad
  rintro ⟨_,d',at_j,_,ok⟩
  obtain rfl := Option.some.inj (at_i.symm.trans at_j)
  exact Witness.refutes replay ok

theorem Corresponds.refutedProgram (h : Corresponds text f)
    (bad : f.verdicts[i]? = some (some w)) : ¬ProgramCorrect text := by
  obtain ⟨_,d,at_i,_,replay⟩ := h.exposesAt bad
  rintro ⟨g,other,ok⟩
  obtain rfl := Option.some.inj (h.1.symm.trans other.1)
  exact Witness.refutes replay (ok d (List.mem_of_getElem? at_i))

theorem Corresponds.allProved (h : Corresponds text f)
    (ok : f.verdicts.all Option.isNone = true) : ProgramCorrect text := by
  refine ⟨f,h,?_⟩
  intro d mem
  apply d.proves (h.scoped mem)
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp ok _ (List.mem_map_of_mem mem))

theorem program_iff (parsed : read text = some f) :
    f.verdicts.all Option.isNone = true ↔ ProgramCorrect text := by
  have h := read_iff.mp parsed
  refine ⟨h.allProved,?_⟩
  intro program
  apply List.all_eq_true.mpr
  rintro (_|w) mem
  · rfl
  obtain ⟨j,at_j⟩ := List.mem_iff_getElem?.mp mem
  exact False.elim (h.refutedProgram at_j program)

end Source.Variance
