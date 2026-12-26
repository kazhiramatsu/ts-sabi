import ProjectProgram
import JavaScriptVersion

/- Match the entire output directory in the dependency order of the source
   project. Import declarations are read from both files. The JavaScript
   body reader, with the local TypeScript signatures, checks the functions,
   contracts and guards of each module separately. -/
namespace Source.Project

namespace Module

private def sameBodies (m o : Module) : Bool :=
  match Scalar.library m.body m.declarations with
  | none => false
  | some fs =>
    decide (JavaScript.library m.body o.body m.declarations = some fs) &&
      fs.all (fun slot => slot.1.isSome || slot.2.isSome)

-- In particular, two unsuccessful parses do not constitute agreement.
def Emits (m o : Module) : Prop :=
  m.Valid ∧ o.Prelude ∧ o.name = m.name ∧ o.imports = m.imports ∧
    JavaScript.bindings o.body = JavaScript.expectedBindings m.body ∧
    sameBodies m o ∧
    ∀ id ∈ JavaScript.guardIds m.declarations,
      JavaScript.guardAtId m.body o.body m.declarations id = predicate m.body m.declarations id

instance (m o : Module) : Decidable (m.Emits o) := by unfold Emits; infer_instance

variable {m o : Module}

theorem Emits.agrees (h : m.Emits o) :
    JavaScript.Agrees m.body o.body m.declarations := by
  obtain ⟨valid, _, _, _, surface, same, guards⟩ := h
  refine ⟨valid.declarations_eq, surface, ?_, guards⟩
  cases read : Scalar.library m.body m.declarations with
  | none => simp [sameBodies, read] at same
  | some fs =>
    simp only [sameBodies, read, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true] at same
    exact ⟨fs, rfl, same⟩

theorem Emits.exports (h : m.Emits o) :
    JavaScript.exportNames o.body = m.exports := by
  obtain ⟨es, read⟩ := h.1.entries_some
  simp only [JavaScript.exportNames, h.agrees.surface, JavaScript.expectedBindings, read,
    Option.map_some, Option.getD_some, List.filterMap_map, Module.exports]
  rfl

end Module

structure Emission (sources outputs : List Module) : Prop where
  size : sources.length = outputs.length
  pairs : ∀ p ∈ sources.zip outputs, p.1.Emits p.2

instance (sources outputs : List Module) : Decidable (Emission sources outputs) :=
  decidable_of_iff (sources.length = outputs.length ∧
    ∀ p ∈ sources.zip outputs, p.1.Emits p.2)
    ⟨fun h => ⟨h.1, h.2⟩, fun e => ⟨e.size, e.pairs⟩⟩

-- Fail on missing or extra output files even before reading the bodies.
def emittedLibrary (sources outputs : List Module) : Option Scalar.Library := do
  guard (sources.length = outputs.length)
  let parts ← (sources.zip outputs).mapM fun (m, o) =>
    JavaScript.library m.body o.body m.declarations
  some parts.flatten

variable {sources outputs : List Module} {entry : List Nat} {m d o p : Module}

private theorem Emission.map_eq (h : Emission sources outputs) {α : Type}
    {f g : Module → α} (pointwise : ∀ m o, m.Emits o → g o = f m) :
    outputs.map g = sources.map f := by
  have equal : (sources.zip outputs).map (g ∘ Prod.snd) =
      (sources.zip outputs).map (f ∘ Prod.fst) :=
    List.map_congr_left fun p mem => pointwise _ _ (h.pairs p mem)
  rw [← List.map_map, ← List.map_map, List.map_fst_zip (Nat.le_of_eq h.size),
    List.map_snd_zip (Nat.le_of_eq h.size.symm)] at equal
  exact equal

theorem Emission.names (h : Emission sources outputs) :
    outputs.map Module.name = sources.map Module.name :=
  h.map_eq fun _ _ ready => ready.2.2.1

theorem Emission.imports (h : Emission sources outputs) :
    outputs.map Module.imports = sources.map Module.imports :=
  h.map_eq fun _ _ ready => ready.2.2.2.1

theorem Emission.exports (h : Emission sources outputs) :
    outputs.map (fun o => JavaScript.exportNames o.body) = sources.map Module.exports :=
  h.map_eq fun _ _ ready => ready.exports

theorem Emission.output (h : Emission sources outputs) (member : m ∈ sources) :
    ∃ o ∈ outputs, m.Emits o := by
  rw [← List.map_fst_zip (Nat.le_of_eq h.size)] at member
  obtain ⟨⟨_, o⟩, hm, rfl⟩ := List.mem_map.mp member
  refine ⟨o, ?_, h.pairs _ hm⟩
  rw [← List.map_snd_zip (Nat.le_of_eq h.size.symm)]
  exact List.mem_map.mpr ⟨_, hm, rfl⟩

theorem Emission.source (h : Emission sources outputs) (member : o ∈ outputs) :
    ∃ m ∈ sources, m.Emits o := by
  rw [← List.map_snd_zip (Nat.le_of_eq h.size.symm)] at member
  obtain ⟨⟨m, _⟩, hm, rfl⟩ := List.mem_map.mp member
  refine ⟨m, ?_, h.pairs _ hm⟩
  rw [← List.map_fst_zip (Nat.le_of_eq h.size)]
  exact List.mem_map.mpr ⟨_, hm, rfl⟩

private theorem Emission.parts (h : Emission sources outputs) :
    (sources.zip outputs).mapM (fun (m, o) => JavaScript.library m.body o.body m.declarations) =
      sources.mapM (fun m => Scalar.library m.body m.declarations) := by
  induction sources generalizing outputs with
  | nil => simp
  | cons m ms ih =>
    cases outputs with
    | nil => cases h.size
    | cons o os =>
      obtain ⟨size, pairs⟩ := h
      rw [List.zip_cons_cons, List.forall_mem_cons] at pairs
      have first : m.Emits o := pairs.1
      simp only [List.zip_cons_cons, List.mapM_cons, first.agrees.library_eq,
        ih (outputs := os) ⟨Nat.succ.inj size, pairs.2⟩]

theorem Emission.library_eq (h : Emission sources outputs) :
    emittedLibrary sources outputs =
      (sources.mapM fun m => Scalar.library m.body m.declarations).map List.flatten := by
  unfold emittedLibrary
  rw [h.parts]
  simp only [guard, h.size, Option.bind_eq_bind]
  cases sources.mapM (fun m => Scalar.library m.body m.declarations) <;> rfl


-- The value export table is taken from the actual output, including
-- exports of guards. Type aliases do not create bindings at runtime.
private theorem unique_name {os : List Module} (distinct : (os.map Module.name).Nodup)
    (x : o ∈ os) (y : p ∈ os) (key : o.name = p.name) : o = p := by
  induction os with
  | nil => cases x
  | cons z zs ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp x with rfl | left <;> rcases List.mem_cons.mp y with rfl | right
    · rfl
    · exact (distinct.1 (List.mem_map.mpr ⟨_, right, key.symm⟩)).elim
    · exact (distinct.1 (List.mem_map.mpr ⟨_, left, key⟩)).elim
    · exact ih distinct.2 left right

theorem Emission.unique (h : Emission sources outputs) (linked : Linked sources entry)
    (ho : o ∈ outputs) (hp : p ∈ outputs) (key : o.name = p.name) : o = p := by
  apply unique_name _ ho hp key
  rw [h.names]
  exact linked.2.1

theorem Emission.resolve (h : Emission sources outputs) (linked : Linked sources entry)
    (member : o ∈ outputs) {i : Import} {n : List Nat}
    (hi : i ∈ o.imports.getD []) (hn : n ∈ i.names) :
    ∃ dep ∈ outputs, dep.name = i.file ∧ n ∈ JavaScript.exportNames dep.body ∧
      ∀ other ∈ outputs, other.name = i.file → other = dep := by
  obtain ⟨m, hm, source⟩ := h.source member
  rw [source.2.2.2.1] at hi
  obtain ⟨d, hd, key, name, _⟩ := linked.resolve hm hi hn
  obtain ⟨dep, present, ready⟩ := h.output hd
  have same := ready.2.2.1.trans key
  exact ⟨dep, present, same, ready.exports.symm ▸ name,
    fun _ ho eq => h.unique linked ho present (eq.trans same.symm)⟩

private theorem imports_iff (x : m.Emits o) (y : d.Emits p) : Imports o p ↔ Imports m d := by
  rw [Imports, Imports, x.2.2.2.1, y.2.2.1]

theorem Emission.qualified (h : Emission sources outputs) (linked : Linked sources entry)
    (member : o ∈ outputs) {base file : Access.Id}
    (binding : o.preamble.bind namespaceBinding = some (base,file)) :
    ∃ names, o.imports = some [⟨file,names⟩] ∧ o.body = Access.erase base o.rawBody ∧
      Access.Checked base o.rawBody names ∧
      ∀ name ∈ names,
        (∃ before after, programLex o.rawBody = some (before ++
          .word base :: .punct 46 :: .word name :: .punct 40 :: after)) ∧
        ∃ dep ∈ outputs, dep.name = file ∧ name ∈ JavaScript.exportNames dep.body ∧
          ∀ other ∈ outputs, other.name = file → other = dep := by
  obtain ⟨m,_,pair⟩ := h.source member
  obtain ⟨names,imps,body,checked⟩ := pair.2.1.qualified binding
  refine ⟨names,imps,body,checked,?_⟩
  intro name mem
  have listed : (⟨file,names⟩ : Import) ∈ o.imports.getD [] := by simp [imps]
  exact ⟨checked.used mem,h.resolve linked member listed mem⟩

theorem Emission.decreases (h : Emission sources outputs) (linked : Linked sources entry)
    (edge : Edge outputs o p) : rank outputs p < rank outputs o := by
  obtain ⟨m, hm, source⟩ := h.source edge.1
  obtain ⟨d, hd, dep⟩ := h.source edge.2.1
  have previous := linked.decreases ⟨hm, hd, (imports_iff source dep).mp edge.2.2⟩
  simpa only [rank, h.names, source.2.2.1, dep.2.2.1] using previous

theorem Emission.acyclic (h : Emission sources outputs) (linked : Linked sources entry) (o : Module) :
    ¬ Relation.TransGen (Edge outputs) o o := by
  suffices earlier : ∀ p, Relation.TransGen (Edge outputs) o p → rank outputs p < rank outputs o from
    fun cycle => Nat.lt_irrefl _ (earlier o cycle)
  intro p path
  induction path with
  | single edge => exact h.decreases linked edge
  | tail _ edge ih => exact Nat.lt_trans (h.decreases linked edge) ih

theorem Emission.reachable (h : Emission sources outputs) (linked : Linked sources entry)
    (member : o ∈ outputs) : Reachable outputs entry o := by
  obtain ⟨m, hm, ready⟩ := h.source member
  induction linked.reachable hm generalizing o with
  | root _ key => exact .root member (ready.2.2.1.trans key)
  | step _ edge ih =>
    obtain ⟨caller, hc, source⟩ := h.output edge.1
    exact .step (ih hc edge.1 source) ⟨hc, member, (imports_iff source ready).mpr edge.2.2⟩

theorem Emission.entry_exports (h : Emission sources outputs) (linked : Linked sources entry) :
    ∃ o ∈ outputs, o.name = entry ∧
      ∀ m ∈ sources, m.name = entry → m.Emits o ∧ JavaScript.exportNames o.body = m.exports := by
  obtain ⟨m, hm, key⟩ := linked.entry_mem
  obtain ⟨o, ho, source⟩ := h.output hm
  refine ⟨o, ho, source.2.2.1.trans key, ?_⟩
  intro s hs name
  rw [linked.unique hs hm (name.trans key.symm)]
  exact ⟨source, source.exports⟩

-- Locate both ends of a call in the parsed JavaScript files. The exports
-- of a TypeScript file alone cannot justify a cross-file JavaScript call.
def emittedOrigins (outputs : List Module) : List (Module × JavaScript.Binding) :=
  outputs.flatMap fun o => ((JavaScript.bindings o.body).getD []).map fun b => (o, b)

theorem Emission.positions (h : Emission sources outputs) :
    (emittedOrigins outputs).map (fun p => (p.1.name, p.2.name)) =
      (origins sources).map (fun p => (p.1.name, p.2.name)) := by
  rw [emittedOrigins, origins, List.map_flatMap, List.map_flatMap,
    List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply h.map_eq
  intro m o valid
  obtain ⟨_, read⟩ := valid.1.entries_some
  simp only [valid.agrees.surface, JavaScript.expectedBindings, Module.headers, read,
    Option.map_some, Option.getD_some, List.map_map, Function.comp_def, JavaScript.expected, valid.2.2.1]

private theorem Emission.locate (h : Emission sources outputs) (linked : Linked sources entry)
    {i : Nat} {f : Header} (member : m ∈ sources) (atSrc : (origins sources)[i]? = some (m, f)) :
    ∃ o ∈ outputs, ∃ b ∈ (JavaScript.bindings o.body).getD [],
      m.Emits o ∧ (emittedOrigins outputs)[i]? = some (o, b) ∧ b.name = f.name := by
  have key := congrArg (fun xs => xs[i]?) h.positions
  simp only [List.getElem?_map, atSrc, Option.map_some] at key
  obtain ⟨⟨o, b⟩, found, eq⟩ := Option.map_eq_some_iff.mp key
  obtain ⟨same, name⟩ := Prod.mk.inj eq
  obtain ⟨_, ho, row⟩ := List.mem_flatMap.mp (List.mem_of_getElem? found)
  obtain ⟨_, hb, eq⟩ := List.mem_map.mp row
  cases eq
  obtain ⟨p, hp, ready⟩ := h.output member
  have match_ : o = p := h.unique linked ho hp (same.trans ready.2.2.1.symm)
  exact ⟨o, ho, b, hb, match_.symm ▸ ready, found, name⟩

theorem Emission.visible (h : Emission sources outputs) {text : List Nat} {ds : List Coverage.Decl}
    (checked : Checked sources entry text ds) {inner outer : Calls.Frame}
    (call : SourceCall text ds inner outer) :
    ∃ o ∈ outputs, ∃ p ∈ outputs,
      ∃ f ∈ (JavaScript.bindings o.body).getD [], ∃ g ∈ (JavaScript.bindings p.body).getD [],
        (emittedOrigins outputs)[outer.id]? = some (o, f) ∧
        (emittedOrigins outputs)[inner.id]? = some (p, g) ∧
        (o = p ∨ Imported o p g.name ∧ g.name ∈ JavaScript.exportNames p.body ∧
          rank outputs p < rank outputs o) := by
  obtain ⟨_, hm, _, hd, _, _, _, _, left, right, access⟩ := checked.visible call
  obtain ⟨o, ho, f, hf, fromJS, caller, _⟩ := h.locate checked.linked hm left
  obtain ⟨p, hp, g, hg, toJS, callee, name⟩ := h.locate checked.linked hd right
  refine ⟨o, ho, p, hp, f, hf, g, hg, caller, callee, ?_⟩
  rcases access with same | imported
  · exact .inl (h.unique checked.linked ho hp
      (fromJS.2.2.1.trans ((congrArg Module.name same).trans toJS.2.2.1.symm)))
  · right
    simpa only [Imported, rank, h.names, fromJS.2.2.2.1, fromJS.2.2.1, toJS.2.2.1,
      toJS.exports, name] using imported

end Source.Project
