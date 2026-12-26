import UMDRead

/- Check a declaration file, a typed implementation and its emitted
   script. Each factory implementation, including private helpers, has
   its own _ensures and its own verdict. -/
namespace ECMA.UMD

abbrev Witness := Namespaces.Witness

structure File where
  surface : Surface
  source : Typed
  tasks : List Namespaces.Task
  deriving DecidableEq, Repr

def File.program (f : File) := f.source.program
def File.table (f : File) := f.program.factory.table
def File.names (f : File) := f.tasks.map fun q => q.entry.qualified
def File.count (f : File) := f.names.length
def File.verdicts (f : File) := f.tasks.map Namespaces.Task.failure
def File.verify (f : File) := f.verdicts.all Option.isNone

def validScope (t : Namespaces.Table) :=
  t.any Namespaces.Entry.implementation &&
    decide (t.map Namespaces.Entry.key).Nodup &&
    decide (t.map Namespaces.Entry.qualified).Nodup &&
    t.all (Namespaces.noShadow t) && t.all (Namespaces.hasPartner t)

def compatible (s : Surface) (src : Typed) :=
  s.check src.program && src.surface.check src.program && validScope src.program.factory.table

def build (s : Surface) (src : Typed) : Option File := do
  _root_.guard (compatible s src)
  let t := src.program.factory.table
  let tasks ← (t.filter Namespaces.Entry.implementation).mapM (Namespaces.taskFor t)
  return ⟨s, src, tasks⟩

def readTriple (decl ts js : List Nat) : Option File := do
  let s ← Reader.declaration decl
  let src ← Reader.source ts
  let out ← Reader.emitted js
  _root_.guard (decide (src.program = out))
  build s src

def check (decl ts js : List Nat) := (readTriple decl ts js).any File.verify

def Corresponds (decl ts js : List Nat) (f : File) :=
  Reader.declaration decl = some f.surface ∧ Reader.source ts = some f.source ∧
    Reader.emitted js = some f.program ∧ build f.surface f.source = some f

def ProgramCorrect (decl ts js : List Nat) :=
  ∃ f, Corresponds decl ts js f ∧ f.program.factory.Correct ∧
    Implements f.surface f.program ∧ Implements f.source.surface f.program ∧
    Available f.surface f.program

def CorrectAt (decl ts js : List Nat) (f : File) (i : Nat) : Prop :=
  Corresponds decl ts js f ∧
  ∃ e, (f.table.filter Namespaces.Entry.implementation)[i]? = some e ∧
    f.names[i]? = some e.qualified ∧ Namespaces.Satisfies f.table e

def CounterexampleAt (decl ts js : List Nat) (f : File) (i : Nat) (w : Witness) : Prop :=
  Corresponds decl ts js f ∧
  ∃ e, (f.table.filter Namespaces.Entry.implementation)[i]? = some e ∧
    f.names[i]? = some w.name ∧ Namespaces.Reproduces f.table e w

variable {decl ts js : List Nat} {f : File} {s : Surface} {src : Typed} {i : Nat} {w : Witness}

theorem build_iff : build s src = some f ↔
    compatible s src = true ∧
    (src.program.factory.table.filter Namespaces.Entry.implementation).mapM
      (Namespaces.taskFor src.program.factory.table) = some f.tasks ∧
    s = f.surface ∧ src = f.source := by
  cases f
  by_cases h : compatible s src = true <;>
    simp [build, h, _root_.guard, failure, bind, Option.bind_eq_some_iff]
  grind

theorem readTriple_iff : readTriple decl ts js = some f ↔ Corresponds decl ts js f := by
  constructor
  · intro h
    obtain ⟨surface, dec, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨typed, input, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨emitted, output, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, same, built⟩ := Option.bind_eq_some_iff.mp rest
    simp [_root_.guard, failure] at same
    obtain rfl := same
    obtain ⟨rfl, rfl⟩ := (build_iff.mp built).2.2
    exact ⟨dec, input, output, built⟩
  · rintro ⟨dec, input, output, built⟩
    simp [readTriple, dec, input, output, built, File.program, _root_.guard]

theorem Corresponds.shapes (h : Corresponds decl ts js f) :
    Implements f.surface f.program ∧ Implements f.source.surface f.program ∧
    validScope f.table = true := by
  have ok := (build_iff.mp h.2.2.2).1
  simp only [compatible, Bool.and_eq_true, Surface.check_iff] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

theorem Corresponds.published (h : Corresponds decl ts js f) (host : Host) :
    (Reader.source ts).bind (fun src => (src.program.load host).receive f.surface.alias) =
      some ⟨host.next, f.program.factory⟩ ∧
    (Reader.emitted js).bind (fun out => (out.load host).receive f.surface.alias) =
      some ⟨host.next, f.program.factory⟩ := by
  rw [h.2.1, h.2.2.1]
  exact ⟨h.shapes.1.available host, h.shapes.1.available host⟩

theorem Corresponds.coverage (h : Corresponds decl ts js f) :
    f.tasks.map Namespaces.Task.entry = f.table.filter Namespaces.Entry.implementation :=
  (Namespaces.tasks_checked (build_iff.mp h.2.2.2).2.1).1

theorem Corresponds.distinct (h : Corresponds decl ts js f) : f.names.Nodup := by
  have valid := h.shapes.2.2
  simp only [validScope, Bool.and_eq_true, decide_eq_true_eq] at valid
  have names : f.names = (f.table.filter Namespaces.Entry.implementation).map
      Namespaces.Entry.qualified := by
    rw [← h.coverage,List.map_map]
    rfl
  rw [names]
  exact valid.1.1.2.sublist (List.filter_sublist.map Namespaces.Entry.qualified)

theorem Corresponds.checked (h : Corresponds decl ts js f)
    {q : Namespaces.Task} (member : q ∈ f.tasks) : q.Valid f.table :=
  ((Namespaces.tasks_checked (build_iff.mp h.2.2.2).2.1).2 q member).1

theorem Corresponds.no_orphans (h : Corresponds decl ts js f)
    {d : Namespaces.Entry} (member : d ∈ f.table) (spec : d.specification = true) :
    ∃ e ∈ f.table, e.implementation = true ∧ d.key = e.postKey := by
  have ok := List.all_eq_true.mp ((Bool.and_eq_true ..).mp h.shapes.2.2).2 d member
  simpa [Namespaces.hasPartner, spec] using ok

theorem Corresponds.verdictAt (h : Corresponds decl ts js f)
    {observation : Option Witness} (observed : f.verdicts[i]? = some observation) :
    ∃ e, (f.table.filter Namespaces.Entry.implementation)[i]? = some e ∧
      f.names[i]? = some e.qualified ∧ Namespaces.Verdict f.table e observation := by
  rw [File.verdicts, List.getElem?_map] at observed
  obtain ⟨q, listed, rfl⟩ := Option.map_eq_some_iff.mp observed
  have valid := h.checked (List.mem_of_getElem? listed)
  refine ⟨q.entry, ?_, ?_, ?_⟩
  · rw [← h.coverage, List.getElem?_map, listed]; rfl
  · simp [File.names, listed]
  · cases out : q.failure with
    | none => exact valid.proves out
    | some w =>
      have bad := valid.reproduces out
      exact ⟨bad, bad.refutes⟩

theorem Corresponds.correctAt (h : Corresponds decl ts js f)
    (ok : f.verdicts[i]? = some none) : CorrectAt decl ts js f i :=
  ⟨h, h.verdictAt ok⟩

theorem Corresponds.exposesAt (h : Corresponds decl ts js f)
    (bad : f.verdicts[i]? = some (some w)) : CounterexampleAt decl ts js f i w := by
  obtain ⟨e, indexed, name, replay, _⟩ := h.verdictAt bad
  have same : e.qualified = w.name := by
    obtain ⟨_,_,_,eq,_⟩ := replay
    exact eq
  exact ⟨h, e, indexed, name.trans (congrArg some same), replay⟩

theorem Corresponds.refutedAt (h : Corresponds decl ts js f)
    (bad : f.verdicts[i]? = some (some w)) : ¬CorrectAt decl ts js f i := by
  obtain ⟨e, indexed, _, _, failed⟩ := h.verdictAt bad
  rintro ⟨_, other, pos, _, valid⟩
  obtain rfl := Option.some.inj (indexed.symm.trans pos)
  exact failed valid

theorem Corresponds.refutedProgram (h : Corresponds decl ts js f)
    (bad : f.verdicts[i]? = some (some w)) : ¬ProgramCorrect decl ts js := by
  obtain ⟨e, indexed, _, _, failed⟩ := h.verdictAt bad
  rintro ⟨other, matched, verified, _⟩
  obtain rfl := Option.some.inj ((readTriple_iff.mpr h).symm.trans (readTriple_iff.mpr matched))
  obtain ⟨belongs, impl⟩ := List.mem_filter.mp (List.mem_of_getElem? indexed)
  exact failed (verified e belongs impl)

theorem Corresponds.checkedAll (h : Corresponds decl ts js f)
    (ok : f.verdicts.all Option.isNone = true) : f.program.factory.Correct := by
  intro e mem impl
  have listed : e ∈ f.tasks.map Namespaces.Task.entry := by
    rw [h.coverage]
    exact List.mem_filter.mpr ⟨mem, impl⟩
  obtain ⟨q, member, rfl⟩ := List.mem_map.mp listed
  have good : q.failure = none :=
    Option.isNone_iff_eq_none.mp (List.all_eq_true.mp ok _ (List.mem_map_of_mem member))
  exact (h.checked member).proves good

theorem Corresponds.allProved (h : Corresponds decl ts js f)
    (ok : f.verdicts.all Option.isNone = true) : ProgramCorrect decl ts js := by
  have valid := h.checkedAll ok
  exact ⟨f, h, valid, h.shapes.1, h.shapes.2.1, h.shapes.1.available_correct valid⟩

theorem program_iff : check decl ts js = true ↔ ProgramCorrect decl ts js := by
  constructor
  · intro accepted
    obtain ⟨file, parsed, ok⟩ := (Option.any_eq_true ..).mp accepted
    exact (readTriple_iff.mp parsed).allProved ok
  · rintro ⟨file, matched, valid, _⟩
    apply (Option.any_eq_true ..).mpr
    refine ⟨file, readTriple_iff.mpr matched, List.all_eq_true.mpr ?_⟩
    intro obs member
    obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨e, pos, _, verdict⟩ := matched.verdictAt atIndex
    cases obs with
    | none => rfl
    | some w =>
      obtain ⟨present, impl⟩ := List.mem_filter.mp (List.mem_of_getElem? pos)
      exact False.elim (verdict.2 (valid e present impl))

end ECMA.UMD
