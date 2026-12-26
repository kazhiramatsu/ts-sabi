import NamespaceProjectProgram

namespace ECMA.Namespaces.Project
open Source

def ProgramCorrect (ts js : Sources) : Prop :=
  ∃ f, Corresponds ts js f ∧ f.Correct

def Failure (ts js : Sources) (f : File) (w : Witness) : Prop :=
  Corresponds ts js f ∧ Violates f.table w

variable {ts js : Sources} {f : File} {w : Witness}

theorem Corresponds.checkedAll (h : Corresponds ts js f) (ok : f.decideAll = true) :
    f.Correct := by
  have all := List.findSome?_eq_none_iff.mp (Option.isNone_iff_eq_none.mp ok)
  intro e mem body
  have key : e ∈ f.tasks.map Task.entry := by rw [h.coverage]; exact List.mem_filter.mpr ⟨mem,body⟩
  obtain ⟨q,listed,rfl⟩ := List.mem_map.mp key
  exact (h.checked q listed).1.proves (all q listed)

theorem Corresponds.violates (h : Corresponds ts js f) (found : f.findExact = some w) :
    Violates f.table w := by
  obtain ⟨before,q,after,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp found
  have mem : q ∈ f.tasks := by simp [eq]
  obtain ⟨valid,_,entry⟩ := h.checked q mem
  exact valid.refutes entry hit

theorem Corresponds.correct (h : Corresponds ts js f) :
    f.decideAll = true ↔ f.Correct := by
  refine ⟨h.checkedAll,fun valid => ?_⟩
  cases found : f.findExact with
  | none => exact Option.isNone_iff_eq_none.mpr found
  | some w => exact False.elim ((h.violates found).refutes valid)

theorem proved_all (parsed : readPair ts js = some f) (accepted : f.decideAll = true) :
    ProgramCorrect ts js := ⟨f,readPair_iff.mp parsed,(readPair_iff.mp parsed).checkedAll accepted⟩

theorem exact_failure (parsed : readPair ts js = some f) (found : f.findExact = some w) :
    Failure ts js f w := ⟨readPair_iff.mp parsed,(readPair_iff.mp parsed).violates found⟩

theorem Failure.refutes (bad : Failure ts js f w) : ¬ ProgramCorrect ts js := by
  rintro ⟨other,matched,valid⟩
  have eq := (readPair_iff.mpr bad.1).symm.trans (readPair_iff.mpr matched)
  obtain rfl := Option.some.inj eq
  exact bad.2.refutes valid

theorem program_iff (parsed : readPair ts js = some f) :
    f.decideAll = true ↔ ProgramCorrect ts js := by
  refine ⟨proved_all parsed,?_⟩
  rintro ⟨other,h,ok⟩
  obtain rfl := Option.some.inj (parsed.symm.trans (readPair_iff.mpr h))
  exact h.correct.mpr ok

theorem decide_pair_iff :
    (readPair ts js).map File.decideAll = some true ↔ ProgramCorrect ts js := by
  constructor
  · intro h
    obtain ⟨g,parsed,accepted⟩ := Option.map_eq_some_iff.mp h
    exact proved_all parsed accepted
  · rintro ⟨g,h,ok⟩
    exact Option.map_eq_some_iff.mpr ⟨g,readPair_iff.mpr h,h.correct.mpr ok⟩

theorem failure_pair (found : (readPair ts js).bind File.findExact = some w) :
    ∃ f, readPair ts js = some f ∧ Failure ts js f w := by
  obtain ⟨g,parsed,hit⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨g,parsed,exact_failure parsed hit⟩

theorem Corresponds.verdicts (h : Corresponds ts js f) (obs : List (Option Witness))
    (ok : f.verdicts = obs) : f.ValidVerdicts obs := by
  subst obs
  refine ⟨by simp [File.verdicts,Assignment.File.verdicts,Assignment.File.names],h.names,?_⟩
  intro i e at_i
  rw [← h.coverage,List.getElem?_map] at at_i
  obtain ⟨q,listed,rfl⟩ := Option.map_eq_some_iff.mp at_i
  have valid := (h.checked q (List.mem_of_getElem? listed)).1
  refine ⟨q.failure,?_,?_,?_⟩
  · simp [Assignment.File.names,listed]
  · simp [Assignment.File.verdicts,listed]
  · cases out : q.failure with
    | none => exact valid.proves out
    | some w =>
      have bad := valid.reproduces out
      exact ⟨bad,bad.refutes⟩

theorem verdict_pair {obs : List (Option Witness)}
    (ok : (readPair ts js).map File.verdicts = some obs) :
    ∃ f, readPair ts js = some f ∧ f.ValidVerdicts obs := by
  obtain ⟨g,parsed,computed⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨g,parsed,(readPair_iff.mp parsed).verdicts obs computed⟩

def CorrectAt (ts js : Sources) (f : File) (i : Nat) : Prop :=
  Corresponds ts js f ∧ ∃ e, (f.table.filter Entry.implementation)[i]? = some e ∧
    f.names[i]? = some e.qualified ∧ Satisfies f.table e

def CounterexampleAt (ts js : Sources) (f : File) (i : Nat) (w : Witness) : Prop :=
  Corresponds ts js f ∧ ∃ e, (f.table.filter Entry.implementation)[i]? = some e ∧
    f.names[i]? = some w.name ∧ Reproduces f.table e w

variable {i : Nat}

theorem Corresponds.verdictAt (h : Corresponds ts js f) {observation : Option Witness}
    (observed : f.verdicts[i]? = some observation) :
    ∃ e, (f.table.filter Entry.implementation)[i]? = some e ∧
      f.names[i]? = some e.qualified ∧ Verdict f.table e observation := by
  rw [File.verdicts,Assignment.File.verdicts,List.getElem?_map] at observed
  obtain ⟨q,at_i,rfl⟩ := Option.map_eq_some_iff.mp observed
  have entry : (f.table.filter Entry.implementation)[i]? = some q.entry := by
    rw [← h.coverage,List.getElem?_map,at_i]; rfl
  obtain ⟨value,name,ok,proof⟩ := (h.verdicts f.verdicts rfl).2.2 i q.entry entry
  simp [Assignment.File.verdicts,at_i] at ok
  subst value
  exact ⟨q.entry,entry,name,proof⟩

theorem Corresponds.correctAt (h : Corresponds ts js f) (ok : f.verdicts[i]? = some none) :
    CorrectAt ts js f i := ⟨h,h.verdictAt ok⟩

theorem Corresponds.exposesAt (h : Corresponds ts js f)
    (bad : f.verdicts[i]? = some (some w)) : CounterexampleAt ts js f i w := by
  obtain ⟨e,at_i,name,replay,_⟩ := h.verdictAt bad
  have same : e.qualified = w.name := by
    obtain ⟨_,_,_,eq,_⟩ := replay
    exact eq
  exact ⟨h,e,at_i,name.trans (congrArg some same),replay⟩

theorem Corresponds.refutedAt (h : Corresponds ts js f)
    (bad : f.verdicts[i]? = some (some w)) : ¬ CorrectAt ts js f i := by
  obtain ⟨e,at_i,_,_,refuted⟩ := h.verdictAt bad
  rintro ⟨_,other,at_i',_,ok⟩
  obtain rfl := Option.some.inj (at_i.symm.trans at_i')
  exact refuted ok

theorem Corresponds.refutedProgram (h : Corresponds ts js f)
    (bad : f.verdicts[i]? = some (some w)) : ¬ ProgramCorrect ts js := by
  obtain ⟨_,e,at_i,_,replay⟩ := h.exposesAt bad
  have mem := (List.mem_filter.mp (List.mem_of_getElem? at_i)).1
  exact Failure.refutes (f := f) (w := w) ⟨h,e,mem,replay⟩

theorem Corresponds.satisfies (h : Corresponds ts js f) (ok : f.decideAll = true) :
    ProgramCorrect ts js := ⟨f,h,h.checkedAll ok⟩

theorem Corresponds.allProved (h : Corresponds ts js f)
    (ok : f.verdicts.all Option.isNone = true) : ProgramCorrect ts js := by
  apply h.satisfies
  rw [File.decideAll,Assignment.File.decideAll,Option.isNone_iff_eq_none,Assignment.File.findExact,List.findSome?_eq_none_iff]
  intro q mem
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp ok _ (List.mem_map_of_mem mem))


-- Quantification is over all implementations in each original module,
-- even ones inaccessible from its public assignment. Each satisfying
-- call returns the value required by that exact declaration's partner.
theorem Corresponds.module_iff (h : Corresponds ts js f) :
    f.Correct ↔ ∀ m ∈ f.chunks, ∀ e ∈ m.image.table, e.implementation = true →
      Satisfies f.table (relocate f.chunks m e) := by
  constructor
  · intro valid m hm e mem impl
    have listed : relocate f.chunks m e ∈ f.tasks.map Task.entry := by
      rw [h.allImplementations]
      exact List.mem_flatMap.mpr ⟨m,hm,List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,impl⟩)⟩
    rw [h.coverage] at listed
    obtain ⟨present,body⟩ := List.mem_filter.mp listed
    exact valid _ present body
  · intro valid e mem impl
    have listed : e ∈ f.tasks.map Task.entry := by
      rw [h.coverage]
      exact List.mem_filter.mpr ⟨mem,impl⟩
    rw [h.allImplementations] at listed
    obtain ⟨m,hm,inside⟩ := List.mem_flatMap.mp listed
    obtain ⟨old,localMem,rfl⟩ := List.mem_map.mp inside
    obtain ⟨present,body⟩ := List.mem_filter.mp localMem
    exact valid _ hm _ present body

theorem Corresponds.full (h : Corresponds ts js f) :
    f.decideAll = true ↔ ∀ m ∈ f.chunks, ∀ e ∈ m.image.table, e.implementation = true →
      Satisfies f.table (relocate f.chunks m e) := h.correct.trans h.module_iff

end ECMA.Namespaces.Project
