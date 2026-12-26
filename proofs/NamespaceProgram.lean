import NamespaceRead
import NamespaceContract

namespace ECMA.Namespaces
open Source

/- A file is admitted only once every implementation has an executable
   postcondition in the same scope. No unpaired specification, repeated
   initialization, shadowed callee or suspended run becomes success. -/
def noShadow (t : Table) (e : Entry) : Bool :=
  !e.scope.contains e.name &&
  match e.fn with
  | none => true
  | some f => (f.params ++ f.result.toList).all fun x => (lexical t x e.scope).isNone

def hasPartner (t : Table) (e : Entry) : Bool :=
  !e.specification || t.any fun d => d.implementation && e.key == d.postKey

def wellScoped (t : Table) : Bool :=
  t.any (fun e => e.fn.isNone) && t.any Entry.implementation &&
    decide (t.map Entry.key).Nodup && decide (t.map Entry.qualified).Nodup &&
    t.all (noShadow t) && t.all (hasPartner t)

structure File where
  table : Table
  tasks : List Task
  deriving DecidableEq, Repr

def build (t : Table) : Option File := do
  _root_.guard (wellScoped t)
  return ⟨t,← (t.filter Entry.implementation).mapM (taskFor t)⟩

def readPair (ts js : List Nat) : Option File := do
  let t ← readTS ts
  let j ← readJS js
  _root_.guard (decide (t = j))
  build t

def File.names (f : File) : List Ident := f.tasks.map fun q => q.entry.qualified

def File.findExact (f : File) : Option Witness := f.tasks.findSome? Task.failure

def File.decideAll (f : File) : Bool := f.findExact.isNone

def File.Correct (f : File) : Prop :=
  ∀ e ∈ f.table, e.implementation = true → Satisfies f.table e

def Task.isMain (q : Task) : Bool := q.entry.scope.isEmpty && q.entry.name == letters "main" &&
  q.entry.exported && q.body.params.isEmpty

def File.main (f : File) : Option Int :=
  (f.tasks.find? Task.isMain).map fun q => q.actual.value []

def Corresponds (ts js : List Nat) (f : File) : Prop :=
  readTS ts = some f.table ∧ readJS js = some f.table ∧ build f.table = some f

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ f.Correct

def Failure (ts js : List Nat) (f : File) (w : Witness) : Prop :=
  Corresponds ts js f ∧ Violates f.table w

variable {t : Table} {f : File} {ts js : List Nat} {w : Witness}

theorem build_iff : build t = some f ↔
    wellScoped t = true ∧ (t.filter Entry.implementation).mapM (taskFor t) = some f.tasks ∧
      t = f.table := by
  cases f
  by_cases h : wellScoped t = true <;> simp [build,h,_root_.guard,failure,bind,Option.bind_eq_some_iff,and_comm]
  grind

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro h
    obtain ⟨s,src,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j,out,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,eq,ok⟩ := Option.bind_eq_some_iff.mp h
    simp [_root_.guard,failure] at eq
    obtain rfl := eq
    obtain rfl := (build_iff.mp ok).2.2
    exact ⟨src,out,ok⟩
  · rintro ⟨src,out,h⟩
    simp [readPair,src,out,h,_root_.guard]

theorem tasks_checked {entries : Table} {tasks : List Task}
    (h : entries.mapM (taskFor t) = some tasks) :
    tasks.map Task.entry = entries ∧ ∀ q ∈ tasks, q.Valid t ∧ q.costOK = true := by
  induction entries generalizing tasks with
  | nil =>
    simp at h
    simp [h]
  | cons e es ih =>
    rw [List.mapM_cons] at h
    obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qs,hqs,tail⟩ := Option.bind_eq_some_iff.mp h
    cases tail
    obtain ⟨key,valid⟩ := taskFor_valid hq
    obtain ⟨keys,rest⟩ := ih hqs
    simp [key,keys,valid]
    exact rest

theorem Corresponds.coverage (h : Corresponds ts js f) :
    f.tasks.map Task.entry = f.table.filter Entry.implementation :=
  (tasks_checked (build_iff.mp h.2.2).2.1).1

theorem Corresponds.checked (h : Corresponds ts js f) (q : Task) (mem : q ∈ f.tasks) :
    q.Valid f.table ∧ q.costOK = true ∧ q.entry ∈ f.table := by
  have ok := (tasks_checked (build_iff.mp h.2.2).2.1).2 q mem
  have entry := List.mem_map_of_mem (f := Task.entry) mem
  rw [h.coverage] at entry
  exact ⟨ok.1,ok.2,(List.mem_filter.mp entry).1⟩

theorem Corresponds.wellScoped (h : Corresponds ts js f) : wellScoped f.table = true :=
  (build_iff.mp h.2.2).1

theorem Corresponds.no_orphans (h : Corresponds ts js f) {d : Entry} (mem : d ∈ f.table)
    (spec : d.specification = true) : ∃ e ∈ f.table, e.implementation = true ∧ d.key = e.postKey := by
  have ok := List.all_eq_true.mp ((Bool.and_eq_true ..).mp h.wellScoped).2 d mem
  simpa [hasPartner,spec] using ok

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
  have valid := h.wellScoped
  simp only [ECMA.Namespaces.wellScoped,Bool.and_eq_true,decide_eq_true_eq] at valid
  rw [h.names]
  exact valid.1.1.2.sublist ((List.filter_sublist).map Entry.qualified)

theorem Corresponds.main_returns {v : Int} (h : Corresponds ts js f) (observed : f.main = some v) :
    ∃ e ∈ f.table, ∃ body post, Contract f.table e body post ∧ e.exported = true ∧
      e.scope = [] ∧ e.name = letters "main" ∧ body.params = [] ∧ Returns f.table [] body [] v := by
  obtain ⟨q,found,rfl⟩ := Option.map_eq_some_iff.mp observed
  have main := List.find?_some (p := Task.isMain) found
  simp only [Task.isMain,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at main
  obtain ⟨⟨⟨scope,name⟩,exposed⟩,arity⟩ := main
  obtain ⟨valid,_,mem⟩ := h.checked q (List.mem_of_find?_eq_some found)
  refine ⟨q.entry,mem,q.body,q.post,valid.1,exposed,scope,name,arity,?_⟩
  rw [← scope]
  exact (valid.runs [] (by simp [arity])).1


/- One verdict per implementation, in source order. Its meaning refers
   to an entry of the independently read module and to concrete calls.
   The failed case pins the replay to that exact entry. -/
def File.verdicts (f : File) := f.tasks.map Task.failure

def Verdict (t : Table) (e : Entry) : Option Witness → Prop
  | none => Satisfies t e
  | some w => Reproduces t e w ∧ ¬Satisfies t e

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

end ECMA.Namespaces
