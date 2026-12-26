import ImportTypeRead

/- Resolve all type references before connecting the typed definitions to
   the actual exports and executable contracts in the emitted ES module.
   The implementation table contains no simulated type-level bindings. -/
namespace ECMA.ImportTypes

abbrev Witness := Namespaces.Witness

structure File where
  declaration : Exports
  source : SourceFile
  tasks : List Namespaces.Task
  deriving DecidableEq

def File.table (f : File) := f.source.table
def File.names (f : File) := f.tasks.map fun q => q.entry.qualified
def File.count (f : File) := f.names.length
def File.verdicts (f : File) := f.tasks.map Namespaces.Task.failure
def File.verify (f : File) := f.verdicts.all Option.isNone
def File.Correct (f : File) :=
  ∀ e ∈ f.table, e.implementation = true → Namespaces.Satisfies f.table e

def validScope (t : Namespaces.Table) :=
  t.any Namespaces.Entry.exported && decide (t.map Namespaces.Entry.key).Nodup &&
    decide (t.map Namespaces.Entry.qualified).Nodup &&
    t.all (Namespaces.noShadow t) && t.all (Namespaces.hasPartner t) &&
    t.all (fun e => !e.exported || e.implementation)

def build (m : Exports) (src : SourceFile) : Option File := do
  _root_.guard (src.check m && validScope src.table)
  let tasks ← (src.table.filter Namespaces.Entry.implementation).mapM (Namespaces.taskFor src.table)
  return ⟨m, src, tasks⟩

def readTriple (decl ts js : List Nat) : Option File := do
  let m ← Reader.declaration decl
  let src ← Reader.source ts
  let out ← Reader.emitted js
  _root_.guard (decide (src.table = out))
  build m src

def check (decl ts js : List Nat) := (readTriple decl ts js).any File.verify

def Corresponds (decl ts js : List Nat) (f : File) :=
  Reader.declaration decl = some f.declaration ∧ Reader.source ts = some f.source ∧
    Reader.emitted js = some f.table ∧ build f.declaration f.source = some f

def ProgramCorrect (decl ts js : List Nat) :=
  ∃ f, Corresponds decl ts js f ∧ f.Correct ∧ Linked f.declaration f.source

def CorrectAt (decl ts js : List Nat) (f : File) (i : Nat) : Prop :=
  Corresponds decl ts js f ∧
  ∃ e, (f.table.filter Namespaces.Entry.implementation)[i]? = some e ∧
    f.names[i]? = some e.qualified ∧ Namespaces.Satisfies f.table e

def CounterexampleAt (decl ts js : List Nat) (f : File) (i : Nat) (w : Witness) : Prop :=
  Corresponds decl ts js f ∧
  ∃ e, (f.table.filter Namespaces.Entry.implementation)[i]? = some e ∧
    f.names[i]? = some w.name ∧ Namespaces.Reproduces f.table e w

variable {decl ts js : List Nat} {f : File} {m : Exports} {src : SourceFile}
  {i : Nat} {w : Witness}

theorem build_iff : build m src = some f ↔
    (src.check m && validScope src.table) = true ∧
    (src.table.filter Namespaces.Entry.implementation).mapM
      (Namespaces.taskFor src.table) = some f.tasks ∧
    m = f.declaration ∧ src = f.source := by
  cases f
  by_cases h : (src.check m && validScope src.table) = true <;>
    simp [build, h, _root_.guard, failure, bind, Option.bind_eq_some_iff]
  grind

theorem readTriple_iff : readTriple decl ts js = some f ↔ Corresponds decl ts js f := by
  constructor
  · intro h
    obtain ⟨table, dec, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨typed, input, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨emitted, output, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, same, built⟩ := Option.bind_eq_some_iff.mp rest
    simp [_root_.guard, failure] at same
    obtain rfl := same
    obtain ⟨rfl, rfl⟩ := (build_iff.mp built).2.2
    exact ⟨dec, input, output, built⟩
  · rintro ⟨dec, input, output, built⟩
    simp [readTriple, dec, input, output, built, File.table, _root_.guard]

theorem Corresponds.linked (h : Corresponds decl ts js f) : Linked f.declaration f.source :=
  (f.source.check_iff f.declaration).mp ((Bool.and_eq_true ..).mp (build_iff.mp h.2.2.2).1).1

theorem Corresponds.scope (h : Corresponds decl ts js f) : validScope f.table = true :=
  ((Bool.and_eq_true ..).mp (build_iff.mp h.2.2.2).1).2

theorem Corresponds.coverage (h : Corresponds decl ts js f) :
    f.tasks.map Namespaces.Task.entry = f.table.filter Namespaces.Entry.implementation :=
  (Namespaces.tasks_checked (build_iff.mp h.2.2.2).2.1).1

theorem Corresponds.distinct (h : Corresponds decl ts js f) : f.names.Nodup := by
  have valid := h.scope
  simp only [validScope, Bool.and_eq_true, decide_eq_true_eq] at valid
  have names : f.names = (f.table.filter Namespaces.Entry.implementation).map
      Namespaces.Entry.qualified := by
    rw [← h.coverage,List.map_map]
    rfl
  rw [names]
  exact valid.1.1.1.2.sublist (List.filter_sublist.map Namespaces.Entry.qualified)

theorem Corresponds.checked (h : Corresponds decl ts js f)
    {q : Namespaces.Task} (member : q ∈ f.tasks) : q.Valid f.table :=
  ((Namespaces.tasks_checked (build_iff.mp h.2.2.2).2.1).2 q member).1

theorem Corresponds.no_orphans (h : Corresponds decl ts js f)
    {d : Namespaces.Entry} (member : d ∈ f.table) (spec : d.specification = true) :
    ∃ e ∈ f.table, e.implementation = true ∧ d.key = e.postKey := by
  have ok := List.all_eq_true.mp ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h.scope).1).2 d member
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
    (ok : f.verdicts.all Option.isNone = true) : f.Correct := by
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
  exact ⟨f, h, valid, h.linked⟩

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


-- Type-only imports and aliases leave no loader or runtime declaration.
-- Every observed function comes from a checked typed definition.
theorem Corresponds.erased (h : Corresponds decl ts js f) :
    (Reader.source ts).map SourceFile.table = Reader.emitted js ∧
    ∀ e ∈ f.table, ∃ d ∈ f.source.functions, d.entry = e ∧ d.Typed f.declaration f.source.aliases := by
  refine ⟨by rw [h.2.1, h.2.2.1]; rfl, ?_⟩
  intro e member
  obtain ⟨d, mem, eq⟩ := List.mem_map.mp member
  exact ⟨d, mem, eq, h.linked.typed d mem⟩

def exported (table : Namespaces.Table) (name : Ident) :=
  (Namespaces.lookup table [] name).filter Namespaces.Entry.exported

theorem Corresponds.exports (h : Corresponds decl ts js f) (name : Ident) :
    (Reader.source ts).bind (fun s => exported s.table name) = exported f.table name ∧
    (Reader.emitted js).bind (fun t => exported t name) = exported f.table name := by
  rw [h.2.1, h.2.2.1]
  exact ⟨rfl, rfl⟩

theorem Corresponds.call (h : Corresponds decl ts js f) (ok : ProgramCorrect decl ts js)
    {e : Namespaces.Entry} {fn : Namespaces.Function} {name : Ident}
    (found : exported f.table name = some e) (body : e.fn = some fn)
    (xs : List Int) (arity : xs.length = fn.params.length) :
    ∃ post v, Namespaces.Contract f.table e fn post ∧
      Namespaces.Returns f.table e.scope fn xs v ∧
      Namespaces.Returns f.table e.scope post xs v := by
  obtain ⟨other, paired, correct, _⟩ := ok
  obtain rfl := Option.some.inj ((readTriple_iff.mpr h).symm.trans (readTriple_iff.mpr paired))
  obtain ⟨entry, visible⟩ := Option.filter_eq_some_iff.mp found
  have member := (Namespaces.lookup_here entry).1
  have impl := List.all_eq_true.mp ((Bool.and_eq_true ..).mp h.scope).2 e member
  simp only [visible, Bool.not_true, Bool.false_or] at impl
  obtain ⟨func, post, contract, valid⟩ := correct e member impl
  obtain rfl := Option.some.inj (body.symm.trans contract.1)
  obtain ⟨v, actual, expected⟩ := valid xs arity
  exact ⟨post, v, contract, actual, expected⟩

-- A change to the sibling requires rechecking the names and their types.
-- Once it links to the same source, all old executions and verdicts apply.
theorem Corresponds.replaceDeclaration (h : Corresponds decl ts js f)
    {newDecl : List Nat} {m : Exports} (parsed : Reader.declaration newDecl = some m)
    (valid : Linked m f.source) : Corresponds newDecl ts js {f with declaration := m} := by
  refine ⟨parsed, h.2.1, h.2.2.1, build_iff.mpr ⟨?_, (build_iff.mp h.2.2.2).2.1, rfl, rfl⟩⟩
  exact (Bool.and_eq_true ..).mpr ⟨(f.source.check_iff m).mpr valid, h.scope⟩

theorem Corresponds.verdicts_unchanged (h : Corresponds decl ts js f)
    {newDecl : List Nat} {other : File} (again : Corresponds newDecl ts js other) :
    f.verdicts = other.verdicts := by
  have same := Option.some.inj (h.2.1.symm.trans again.2.1)
  have linked : Linked other.declaration f.source := same.symm ▸ again.linked
  have pair := h.replaceDeclaration again.1 linked
  have eq := Option.some.inj ((readTriple_iff.mpr pair).symm.trans (readTriple_iff.mpr again))
  have unchanged := congrArg File.verdicts eq
  exact unchanged

theorem ProgramCorrect.replaceDeclaration (ok : ProgramCorrect decl ts js)
    (h : Corresponds decl ts js f) {newDecl : List Nat} {m : Exports}
    (parsed : Reader.declaration newDecl = some m) (valid : Linked m f.source) :
    ProgramCorrect newDecl ts js := by
  obtain ⟨other, paired, verified, _⟩ := ok
  obtain rfl := Option.some.inj ((readTriple_iff.mpr h).symm.trans (readTriple_iff.mpr paired))
  exact ⟨{f with declaration := m}, h.replaceDeclaration parsed valid, verified, valid⟩

end ECMA.ImportTypes
