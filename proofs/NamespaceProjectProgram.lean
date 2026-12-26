import NamespaceProjectLink

namespace ECMA.Namespaces.Project
open Source

/- The two decoders must agree before any function is checked. Equality
   includes dependency order, each binding's literal destination and
   every module's assignment, local declarations and normalized calls. -/
structure File where
  chunks : List Chunk
  program : Assignment.File
  deriving DecidableEq, Repr

abbrev File.table (f : File) := f.program.table
abbrev File.path (f : File) := f.program.path
abbrev File.tasks (f : File) := f.program.tasks
abbrev File.names (f : File) := f.program.names
abbrev File.invoke (f : File) := f.program.invoke
abbrev File.main (f : File) := f.program.main
abbrev File.findExact (f : File) := f.program.findExact
abbrev File.verdicts (f : File) := f.program.verdicts
abbrev File.decideAll (f : File) := f.program.decideAll
abbrev File.Correct (f : File) := f.program.Correct
abbrev File.ValidVerdicts (f : File) := f.program.ValidVerdicts
abbrev Witness := ECMA.Namespaces.Witness

def readPair (ts js : Sources) : Option File := do
  let src ← readTS ts
  let out ← readJS js
  _root_.guard (decide (src = out))
  let image ← assemble src
  let root ← image.assigned
  let tasks ← (image.table.filter Entry.implementation).mapM (taskFor image.table)
  return ⟨src,⟨image,root,tasks⟩⟩

structure Corresponds (ts js : Sources) (f : File) : Prop where
  typed : readTS ts = some f.chunks
  emitted : readJS js = some f.chunks
  initialized : assemble f.chunks = some f.program.toImage
  assigned : f.program.toImage.assigned = some f.program.root
  compiled : (f.table.filter Entry.implementation).mapM (taskFor f.table) = some f.tasks

variable {ts js : Sources} {f : File} {m : Chunk}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro h
    obtain ⟨src,left,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨out,right,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,eq,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨image,linked,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨root,chosen,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tasks,checked,h⟩ := Option.bind_eq_some_iff.mp h
    simp [_root_.guard,failure] at eq
    rw [← eq] at right
    cases h
    exact ⟨left,right,linked,chosen,checked⟩
  · cases f with
    | mk chunks program =>
      cases program with
      | mk image root tasks =>
        rintro ⟨left,right,linked,chosen,checked⟩
        change readTS ts = some chunks at left
        change readJS js = some chunks at right
        change assemble chunks = some image at linked
        change image.assigned = some root at chosen
        change (image.table.filter Entry.implementation).mapM (taskFor image.table) = some tasks at checked
        simp [readPair,left,right,linked,chosen,checked,_root_.guard]

theorem Corresponds.sources (h : Corresponds ts js f) :
    f.chunks.map Chunk.name = ts.map Prod.fst ∧ f.chunks.map Chunk.name = js.map Prod.fst ∧
      (f.chunks.map Chunk.name).Nodup := by
  obtain ⟨_,order,_⟩ := assemble_iff.mp h.initialized
  exact ⟨(decode_list h.typed).1,(decode_list h.emitted).1,order.2.1⟩

theorem Corresponds.origin (h : Corresponds ts js f) (mem : m ∈ f.chunks) :
    m.valid = true ∧ (∃ s ∈ ts, decode true s = some m) ∧ ∃ s ∈ js, decode false s = some m := by
  obtain ⟨s,listed,decoded⟩ := (decode_list h.typed).2 _ mem
  exact ⟨(decode_origin decoded).2.1,⟨s,listed,decoded⟩,(decode_list h.emitted).2 _ mem⟩

theorem Corresponds.linked (h : Corresponds ts js f) (mem : m ∈ f.chunks) :
    Project.linked f.chunks f.table m = true := by
  obtain ⟨_,_,_,_,all⟩ := assemble_iff.mp h.initialized
  exact all _ mem

theorem Corresponds.entrypoint (h : Corresponds ts js f) :
    ∃ entry root, Ordered f.chunks entry ∧ f.path = entry.address ∧
      entry.image.assigned = some root ∧ f.program.root = relocate f.chunks entry root := by
  obtain ⟨entry,order,image,_⟩ := assemble_iff.mp h.initialized
  have path : f.path = entry.address := congrArg Assignment.Image.path image
  obtain ⟨root,assigned,reached⟩ := linked_assignment (h.linked (List.mem_of_getLast? order.1))
  have final : target f.table [] [] f.path = some f.program.root ∧ f.program.root.specification = false := by
    simpa [Assignment.Image.assigned,bind,Option.bind_eq_some_iff,_root_.guard,failure] using h.assigned
  rw [← path] at reached
  exact ⟨entry,root,order,path,assigned,Option.some.inj (final.1.symm.trans reached)⟩

theorem Corresponds.coverage (h : Corresponds ts js f) :
    f.tasks.map Task.entry = f.table.filter Entry.implementation :=
  (tasks_checked h.compiled).1

-- Exact source order, including private functions of every dependency.
theorem Corresponds.allImplementations (h : Corresponds ts js f) :
    f.tasks.map Task.entry = f.chunks.flatMap fun m =>
      (m.image.table.filter Entry.implementation).map (relocate f.chunks m) := by
  obtain ⟨_,_,image,_⟩ := assemble_iff.mp h.initialized
  have table : f.table = combined f.chunks := congrArg Assignment.Image.table image
  rw [h.coverage,table,implementations]

theorem Corresponds.checked (h : Corresponds ts js f) (q : Task) (mem : q ∈ f.tasks) :
    q.Valid f.table ∧ q.costOK = true ∧ q.entry ∈ f.table := by
  have ok := (tasks_checked h.compiled).2 q mem
  have entry := List.mem_map_of_mem (f := Task.entry) mem
  rw [h.coverage] at entry
  exact ⟨ok.1,ok.2,(List.mem_filter.mp entry).1⟩

theorem Corresponds.names (h : Corresponds ts js f) :
    f.names = (f.table.filter Entry.implementation).map Entry.qualified := by
  rw [← h.coverage,List.map_map]
  rfl

theorem Corresponds.distinct (h : Corresponds ts js f) : f.names.Nodup := by
  obtain ⟨_,_,_,valid,_⟩ := assemble_iff.mp h.initialized
  simp only [Assignment.Image.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  rw [h.names]
  exact valid.1.1.1.2.sublist ((List.filter_sublist).map Entry.qualified)

theorem Corresponds.invoked {path : List Ident} {xs : List Int} {out : Int}
    (h : Corresponds ts js f) (call : f.invoke path xs = some out) :
    ∃ e ∈ f.table, ∃ body post, Assignment.Published f.table f.program.root path e ∧
      Contract f.table e body post ∧ xs.length = body.params.length ∧
      Returns f.table e.scope body xs out := by
  obtain ⟨q,found,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨_,arity,eq⟩ := Option.bind_eq_some_iff.mp call
  simp [_root_.guard,failure] at arity
  cases eq
  obtain ⟨mem,visible⟩ := Assignment.taskAt_found found
  obtain ⟨valid,_,present⟩ := h.checked q mem
  exact ⟨q.entry,present,q.body,q.post,visible,valid.1,arity,(valid.runs xs arity).1⟩

theorem Corresponds.main_returns {out : Int} (h : Corresponds ts js f) (call : f.main = some out) :
    ∃ e ∈ f.table, ∃ body post, Assignment.Published f.table f.program.root f.program.mainPath e ∧
      Contract f.table e body post ∧ ([] : List Int).length = body.params.length ∧
      Returns f.table e.scope body [] out := h.invoked call

end ECMA.Namespaces.Project
