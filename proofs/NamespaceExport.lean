import NamespaceExportRead

namespace ECMA.Namespaces.Export
open Source

structure File where
  modules : List Module
  program : ECMA.Namespaces.File
  deriving DecidableEq, Repr

abbrev File.table (f : File) := f.program.table
abbrev File.tasks (f : File) := f.program.tasks
abbrev File.names (f : File) := f.program.names
abbrev File.findExact (f : File) := f.program.findExact
abbrev File.verdicts (f : File) := f.program.verdicts
abbrev File.decideAll (f : File) := f.program.decideAll
abbrev File.Correct (f : File) := f.program.Correct
abbrev File.ValidVerdicts (f : File) := f.program.ValidVerdicts
abbrev Witness := ECMA.Namespaces.Witness

def File.invoke (f : File) (path : List Ident) (xs : List Int) : Option Int := do
  let entry ← f.modules.getLast?
  let ref ← select f.modules entry path
  let e ← ref.value
  let q ← f.tasks.find? fun q => decide (q.entry = relocate f.modules ref.owner e)
  _root_.guard (xs.length == q.body.params.length)
  return q.actual.value xs

def File.main (f : File) := f.invoke [letters "main"] []

def readPair (ts js : Sources) : Option File := do
  let src ← readTS ts
  let out ← readJS js
  _root_.guard (decide (src = out))
  let table ← prepare src
  return ⟨src,← build table⟩

structure Corresponds (ts js : Sources) (f : File) : Prop where
  typed : readTS ts = some f.modules
  emitted : readJS js = some f.modules
  initialized : prepare f.modules = some f.table
  compiled : build f.table = some f.program

variable {ts js : Sources} {f : File} {m : Module}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro h
    obtain ⟨src,left,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨out,right,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,eq,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,linked,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨program,compiled,h⟩ := Option.bind_eq_some_iff.mp h
    simp [_root_.guard,failure] at eq
    rw [← eq] at right
    cases h
    obtain rfl := (build_iff.mp compiled).2.2
    exact ⟨left,right,linked,compiled⟩
  · rintro ⟨left,right,linked,built⟩
    simp [readPair,left,right,linked,built,_root_.guard]

theorem Corresponds.sources (h : Corresponds ts js f) :
    f.modules.map Module.name = ts.map Prod.fst ∧ f.modules.map Module.name = js.map Prod.fst ∧
      (f.modules.map Module.name).Nodup := by
  obtain ⟨⟨_,order⟩,_⟩ := prepare_iff.mp h.initialized
  exact ⟨(decode_list h.typed).1,(decode_list h.emitted).1,order.distinct⟩

theorem Corresponds.origin (h : Corresponds ts js f) (mem : m ∈ f.modules) :
    m.valid = true ∧ (∃ s ∈ ts, decode true s = some m) ∧ ∃ s ∈ js, decode false s = some m := by
  obtain ⟨s,listed,decoded⟩ := (decode_list h.typed).2 _ mem
  exact ⟨(decode_origin decoded).2.1,⟨s,listed,decoded⟩,(decode_list h.emitted).2 _ mem⟩

theorem Corresponds.order (h : Corresponds ts js f) : ∃ entry, Ordered f.modules entry :=
  (prepare_iff.mp h.initialized).1

theorem Corresponds.linked (h : Corresponds ts js f) (mem : m ∈ f.modules) :
    Export.linked f.modules f.table m = true := (prepare_iff.mp h.initialized).2.2 _ mem

theorem Corresponds.reachable (h : Corresponds ts js f) (mem : m ∈ f.modules) :
    ∃ entry, f.modules.getLast? = some entry ∧
      (m = entry ∨ Relation.TransGen (Project.Edge (nodes f.modules)) entry.graphNode m.graphNode) ∧
      ¬ Relation.TransGen (Project.Edge (nodes f.modules)) m.graphNode m.graphNode := by
  obtain ⟨entry,order⟩ := h.order
  refine ⟨entry,order.1,?_,order.2.acyclic _⟩
  rcases order.2.closure.mp (List.mem_map_of_mem (f := Module.graphNode) mem) with eq | path
  · exact .inl (Project.unique_name order.distinct mem (List.mem_of_getLast? order.1)
      (congrArg Project.Chunk.name eq))
  exact .inr path

theorem Corresponds.coverage (h : Corresponds ts js f) :
    f.tasks.map Task.entry = f.table.filter Entry.implementation :=
  (tasks_checked (build_iff.mp h.compiled).2.1).1

theorem Corresponds.allImplementations (h : Corresponds ts js f) :
    f.tasks.map Task.entry = f.modules.flatMap fun m =>
      (m.table.filter Entry.implementation).map (relocate f.modules m) := by
  rw [h.coverage,(prepare_iff.mp h.initialized).2.1,implementations]

theorem Corresponds.checked (h : Corresponds ts js f) (q : Task) (mem : q ∈ f.tasks) :
    q.Valid f.table ∧ q.costOK = true ∧ q.entry ∈ f.table := by
  have ok := (tasks_checked (build_iff.mp h.compiled).2.1).2 q mem
  have entry := List.mem_map_of_mem (f := Task.entry) mem
  rw [h.coverage] at entry
  exact ⟨ok.1,ok.2,(List.mem_filter.mp entry).1⟩

theorem Corresponds.names (h : Corresponds ts js f) :
    f.names = (f.table.filter Entry.implementation).map Entry.qualified := by
  rw [← h.coverage,List.map_map]
  rfl

theorem Corresponds.distinct (h : Corresponds ts js f) : f.names.Nodup := by
  have valid := (build_iff.mp h.compiled).1
  simp only [wellScoped,Bool.and_eq_true,decide_eq_true_eq] at valid
  rw [h.names]
  exact valid.1.1.2.sublist ((List.filter_sublist).map Entry.qualified)

def Observed (f : File) (path : List Ident) (xs : List Int) (out : Int) : Prop :=
  ∃ entry ref e body post, f.modules.getLast? = some entry ∧ Route f.modules entry path ref ∧
    ref.value = some e ∧ Contract f.table (relocate f.modules ref.owner e) body post ∧
    xs.length = body.params.length ∧ Returns f.table (e.scope ++ [ref.owner.key]) body xs out ∧
    (f.Correct → Returns f.table (e.scope ++ [ref.owner.key]) post xs out)

theorem Corresponds.invoked {path : List Ident} {xs : List Int} {out : Int}
    (h : Corresponds ts js f) (call : f.invoke path xs = some out) : Observed f path xs out := by
  obtain ⟨entry,last,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨ref,chosen,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨e,source,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨q,found,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨_,arity,eq⟩ := Option.bind_eq_some_iff.mp call
  simp [_root_.guard,failure] at arity
  cases eq
  have same := of_decide_eq_true
    (List.find?_some (p := fun q : Task => decide (q.entry = relocate f.modules ref.owner e)) found)
  obtain ⟨valid,_,present⟩ := h.checked q (List.mem_of_find?_eq_some found)
  have got := (valid.runs xs arity).1
  have pair := valid.1
  rw [same] at pair got
  refine ⟨entry,ref,e,q.body,q.post,last,select_iff.mp chosen,source,pair,arity,got,?_⟩
  intro all
  obtain ⟨_,_,other,holds⟩ := all q.entry present valid.1.implementation
  obtain ⟨rfl,rfl⟩ := valid.1.unique other
  obtain ⟨v,response,expected⟩ := holds xs arity
  obtain rfl := (valid.runs xs arity).1.unique response
  rw [same] at expected
  exact expected

theorem Corresponds.main_returns {out : Int} (h : Corresponds ts js f) (call : f.main = some out) :
    Observed f [letters "main"] [] out := h.invoked call

end ECMA.Namespaces.Export

namespace ECMA.Namespaces.Export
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
  refine ⟨by simp [File.verdicts,ECMA.Namespaces.File.verdicts,ECMA.Namespaces.File.names],h.names,?_⟩
  intro i e at_i
  rw [← h.coverage,List.getElem?_map] at at_i
  obtain ⟨q,listed,rfl⟩ := Option.map_eq_some_iff.mp at_i
  have valid := (h.checked q (List.mem_of_getElem? listed)).1
  refine ⟨q.failure,?_,?_,?_⟩
  · simp [ECMA.Namespaces.File.names,listed]
  · simp [ECMA.Namespaces.File.verdicts,listed]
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
  rw [File.verdicts,ECMA.Namespaces.File.verdicts,List.getElem?_map] at observed
  obtain ⟨q,at_i,rfl⟩ := Option.map_eq_some_iff.mp observed
  have entry : (f.table.filter Entry.implementation)[i]? = some q.entry := by
    rw [← h.coverage,List.getElem?_map,at_i]; rfl
  obtain ⟨value,name,ok,proof⟩ := (h.verdicts f.verdicts rfl).2.2 i q.entry entry
  simp [ECMA.Namespaces.File.verdicts,at_i] at ok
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
  rw [File.decideAll,ECMA.Namespaces.File.decideAll,Option.isNone_iff_eq_none,ECMA.Namespaces.File.findExact,List.findSome?_eq_none_iff]
  intro q mem
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp ok _ (List.mem_map_of_mem mem))


-- Quantification is over all implementations in each original module,
-- even ones inaccessible from its public assignment. Each satisfying
-- call returns the value required by that exact declaration's partner.
theorem Corresponds.module_iff (h : Corresponds ts js f) :
    f.Correct ↔ ∀ m ∈ f.modules, ∀ e ∈ m.table, e.implementation = true →
      Satisfies f.table (relocate f.modules m e) := by
  constructor
  · intro valid m hm e mem impl
    have listed : relocate f.modules m e ∈ f.tasks.map Task.entry := by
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
    f.decideAll = true ↔ ∀ m ∈ f.modules, ∀ e ∈ m.table, e.implementation = true →
      Satisfies f.table (relocate f.modules m e) := h.correct.trans h.module_iff

end ECMA.Namespaces.Export
