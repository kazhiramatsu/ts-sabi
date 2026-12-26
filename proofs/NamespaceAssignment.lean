import NamespaceAssignmentCall

namespace ECMA.Namespaces.Assignment
open Source

/- Apply the same per-declaration decision used for ES modules. An export
   assignment can designate just one function, but the obligations
   include the private helpers and all unselected siblings as well. -/
abbrev Witness := ECMA.Namespaces.Witness

def File.names (f : File) : List Ident := f.tasks.map fun q => q.entry.qualified

def File.findExact (f : File) : Option Witness := f.tasks.findSome? Task.failure

def File.decideAll (f : File) : Bool := f.findExact.isNone

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ f.Correct

def Failure (ts js : List Nat) (f : File) (w : Witness) : Prop :=
  Corresponds ts js f ∧ Violates f.table w

variable {ts js : List Nat} {f : File} {w : Witness}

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

theorem Corresponds.names (h : Corresponds ts js f) :
    f.names = (f.table.filter Entry.implementation).map Entry.qualified := by
  rw [← h.coverage,List.map_map]
  rfl

theorem Corresponds.distinct (h : Corresponds ts js f) : f.names.Nodup := by
  have valid := h.2.2.1
  simp only [Image.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  rw [h.names]
  exact valid.1.1.1.2.sublist ((List.filter_sublist).map Entry.qualified)

/- One verdict per implementation, in source order. Its meaning refers
   to an entry of the independently read module and to concrete calls.
   The failed case pins the replay to that exact entry. -/
def File.verdicts (f : File) := f.tasks.map Task.failure

def File.ValidVerdicts (f : File) (obs : List (Option Witness)) : Prop :=
  obs.length = f.names.length ∧ f.names = (f.table.filter Entry.implementation).map Entry.qualified ∧
    ∀ (i : Nat) e, (f.table.filter Entry.implementation)[i]? = some e →
      ∃ result, f.names[i]? = some e.qualified ∧ obs[i]? = some result ∧ Verdict f.table e result

theorem Corresponds.verdicts (h : Corresponds ts js f) (obs : List (Option Witness))
    (ok : f.verdicts = obs) : f.ValidVerdicts obs := by
  subst obs
  refine ⟨by simp [File.verdicts,File.names],h.names,?_⟩
  intro i e at_i
  rw [← h.coverage,List.getElem?_map] at at_i
  obtain ⟨q,listed,rfl⟩ := Option.map_eq_some_iff.mp at_i
  have valid := (h.checked q (List.mem_of_getElem? listed)).1
  refine ⟨q.failure,?_,?_,?_⟩
  · simp [File.names,listed]
  · simp [File.verdicts,listed]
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

def CorrectAt (ts js : List Nat) (f : File) (i : Nat) : Prop :=
  Corresponds ts js f ∧ ∃ e, (f.table.filter Entry.implementation)[i]? = some e ∧
    f.names[i]? = some e.qualified ∧ Satisfies f.table e

def CounterexampleAt (ts js : List Nat) (f : File) (i : Nat) (w : Witness) : Prop :=
  Corresponds ts js f ∧ ∃ e, (f.table.filter Entry.implementation)[i]? = some e ∧
    f.names[i]? = some w.name ∧ Reproduces f.table e w

variable {i : Nat}

theorem Corresponds.verdictAt (h : Corresponds ts js f) {observation : Option Witness}
    (observed : f.verdicts[i]? = some observation) :
    ∃ e, (f.table.filter Entry.implementation)[i]? = some e ∧
      f.names[i]? = some e.qualified ∧ Verdict f.table e observation := by
  rw [File.verdicts,List.getElem?_map] at observed
  obtain ⟨q,at_i,rfl⟩ := Option.map_eq_some_iff.mp observed
  have entry : (f.table.filter Entry.implementation)[i]? = some q.entry := by
    rw [← h.coverage,List.getElem?_map,at_i]; rfl
  obtain ⟨value,name,ok,proof⟩ := (h.verdicts f.verdicts rfl).2.2 i q.entry entry
  simp [File.verdicts,at_i] at ok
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
  rw [File.decideAll,Option.isNone_iff_eq_none,File.findExact,List.findSome?_eq_none_iff]
  intro q mem
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp ok _ (List.mem_map_of_mem mem))

end ECMA.Namespaces.Assignment
