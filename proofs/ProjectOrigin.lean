import ProjectCoverage
import ProjectOutput

/- Check both directions of coverage. Each global obligation belongs to
   one source file. Its slots name definitions in the corresponding
   emitted file, including non-exported functions and guards. -/

namespace Source.Project
open Primitive Coverage Scalar

variable {ms outputs : List Module} {entry : List Nat} {t : Task}
    {m o : Module} {h : Header} {i : Nat}

theorem ProgramCorrect.at_origin (ok : ProgramCorrect ms entry)
    (source : (origins ms)[i]? = some (m, h)) :
    ∃ t, DeclarationLaw ms m h i t := by
  obtain ⟨hm, hh⟩ := origin_member source
  obtain ⟨k, t, law⟩ := ok.each_header hm hh
  have idx : i = k := congrArg Decl.id (law.unique _ (origin_declaration source) rfl)
  subst k
  exact ⟨t, law⟩

-- Every global obligation belongs to a single file and can be read
-- entirely from original declarations of that file.
theorem ProgramCorrect.each_task (ok : ProgramCorrect ms entry)
    (ht : t ∈ tasks (declarations ms)) :
    ∃ m ∈ ms, (∀ j ∈ slots t, ∃ h ∈ m.headers, DeclarationLaw ms m h j t) ∧
      ∀ j ∈ slots t, ∀ n h, (origins ms)[j]? = some (n, h) → n = m := by
  obtain ⟨i, used⟩ : ∃ i, i ∈ slots t := by cases t <;> exact ⟨_, List.mem_cons_self⟩
  obtain ⟨d, hd, rfl⟩ := (exact_ids ok.2.1 i).mp (List.mem_flatMap.mpr ⟨_, ht, used⟩)
  obtain ⟨⟨⟨m, h⟩, k⟩, position, rfl⟩ := List.mem_map.mp hd
  have source : (origins ms)[k]? = some (m, h) := List.mem_zipIdx_iff_getElem?.mp position
  obtain ⟨_, cert⟩ := ok.at_origin source
  obtain rfl := cert.only _ ht used
  refine ⟨m, (origin_member source).1, ?_, ?_⟩
  · intro j mem
    obtain ⟨_, _, found, _⟩ := cert.same_file j mem
    obtain ⟨_, other⟩ := ok.at_origin found
    obtain rfl := other.only _ ht mem
    exact ⟨_, (origin_member found).2, other⟩
  · intro j mem n g found
    obtain ⟨_, _, same, _⟩ := cert.same_file j mem
    exact (Prod.mk.inj (Option.some.inj (found.symm.trans same))).1

-- The JS parser must find a definition with the same export flag,
-- function or arrow form, name and parameter list at the same index.
def EmittedAt (outputs : List Module) (m o : Module) (h : Header) (i : Nat) : Prop :=
  ∃ e ∈ (entries m.body).getD [], e.head = h ∧
    ∃ f ∈ (JavaScript.definitions o.body).getD [], f.binding = JavaScript.expected e ∧
      (emittedOrigins outputs)[i]? = some (o, f.binding)

private theorem binding_iff {b : JavaScript.Binding} :
    b ∈ (JavaScript.bindings o.body).getD [] ↔
    ∃ f ∈ (JavaScript.definitions o.body).getD [], f.binding = b := by
  unfold JavaScript.bindings
  cases JavaScript.definitions o.body <;> simp [List.mem_map]

theorem DeclarationLaw.emitted (law : DeclarationLaw ms m h i t)
    (ok : EmittedCorrect ms outputs entry) (ho : o ∈ outputs) (ready : m.Emits o) :
    EmittedAt outputs m o h i := by
  have key := congrArg (fun xs => xs[i]?) ok.1.positions
  simp only [List.getElem?_map, law.origin, Option.map_some] at key
  obtain ⟨⟨p, b⟩, found, eq⟩ := Option.map_eq_some_iff.mp key
  obtain ⟨same, name⟩ := Prod.mk.inj eq
  obtain ⟨_, hp, row⟩ := List.mem_flatMap.mp (List.mem_of_getElem? found)
  obtain ⟨_, hb, eq⟩ := List.mem_map.mp row
  cases eq
  have eq := ok.1.unique ok.2.1.linked hp ho (same.trans ready.2.2.1.symm)
  subst p
  obtain ⟨f, hf, binding⟩ := binding_iff.mp hb
  obtain ⟨es, read⟩ := ready.1.entries_some
  simp only [ready.agrees.surface, JavaScript.expectedBindings, read, Option.map_some,
    Option.getD_some] at hb
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
  have mem : e ∈ (entries m.body).getD [] := by rwa [read]
  have hh : e.head ∈ m.headers := List.mem_map_of_mem (f := Entry.head) mem
  obtain ⟨_, _, src⟩ := (ok.1.correct_iff.mp ok).each_header (origin_member law.origin).1 hh
  exact ⟨e, mem, (src.same_name law name).2.1, f, hf, binding, by rwa [binding]⟩

theorem EmittedCorrect.each_header (ok : EmittedCorrect ms outputs entry)
    (hm : m ∈ ms) (hh : h ∈ m.headers) :
    ∃ o ∈ outputs, m.Emits o ∧ ∃ i t, DeclarationLaw ms m h i t ∧
      EmittedAt outputs m o h i ∧ EmittedLaw ms outputs t := by
  obtain ⟨i, t, law⟩ := (ok.1.correct_iff.mp ok).each_header hm hh
  obtain ⟨o, ho, ready⟩ := ok.1.output hm
  exact ⟨o, ho, ready, i, t, law, law.emitted ok ho ready, ok.2.2.2 t law.member⟩

theorem EmittedCorrect.each_declaration (ok : EmittedCorrect ms outputs entry)
    (hm : m ∈ ms) {d : Decl} (hd : d ∈ m.declarations) :
    ∃ o ∈ outputs, m.Emits o ∧ ∃ i t, DeclarationLaw ms m (header d) i t ∧
      EmittedAt outputs m o (header d) i ∧ EmittedLaw ms outputs t :=
  ok.each_header hm (Module.header_iff.mpr ⟨d, hd, rfl⟩)

theorem EmittedCorrect.each_task (ok : EmittedCorrect ms outputs entry)
    (ht : t ∈ tasks (declarations ms)) :
    ∃ m ∈ ms, ∃ o ∈ outputs, m.Emits o ∧ EmittedLaw ms outputs t ∧
      ∀ j ∈ slots t, ∃ h ∈ m.headers, DeclarationLaw ms m h j t ∧ EmittedAt outputs m o h j := by
  obtain ⟨m, hm, slots, _⟩ := (ok.1.correct_iff.mp ok).each_task ht
  obtain ⟨o, ho, ready⟩ := ok.1.output hm
  refine ⟨m, hm, o, ho, ready, ok.2.2.2 t ht, ?_⟩
  intro j used
  obtain ⟨h, hh, law⟩ := slots j used
  exact ⟨_, hh, law, law.emitted ok ho ready⟩

-- Starting from an actual definition in any output file recovers its
-- source entry and the same obligation as the forward direction.
theorem EmittedCorrect.each_definition (ok : EmittedCorrect ms outputs entry)
    (ho : o ∈ outputs) {f : JavaScript.Definition}
    (hf : f ∈ (JavaScript.definitions o.body).getD []) :
    ∃ m ∈ ms, m.Emits o ∧ ∃ e ∈ (entries m.body).getD [], JavaScript.expected e = f.binding ∧
      ∃ i t, DeclarationLaw ms m e.head i t ∧ (emittedOrigins outputs)[i]? = some (o, f.binding) ∧
        EmittedLaw ms outputs t ∧
        ∀ j ∈ slots t, ∃ g ∈ m.headers, DeclarationLaw ms m g j t ∧ EmittedAt outputs m o g j := by
  have member : (o, f.binding) ∈ emittedOrigins outputs :=
    List.mem_flatMap.mpr ⟨o, ho, List.mem_map.mpr ⟨_, binding_iff.mpr ⟨_, hf, rfl⟩, rfl⟩⟩
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp member
  have key := congrArg (fun xs => xs[i]?) ok.1.positions.symm
  simp only [List.getElem?_map, found, Option.map_some] at key
  obtain ⟨⟨m, h⟩, source, eq⟩ := Option.map_eq_some_iff.mp key
  have hm := (origin_member source).1
  obtain ⟨p, hp, ready⟩ := ok.1.output hm
  have same := ok.1.unique ok.2.1.linked hp ho (ready.2.2.1.trans (Prod.mk.inj eq).1)
  subst p
  have correct := ok.1.correct_iff.mp ok
  obtain ⟨t, law⟩ := correct.at_origin source
  obtain ⟨e, he, rfl, _, _, binding, position⟩ := law.emitted ok ho ready
  have js := (Prod.mk.inj (Option.some.inj (position.symm.trans found))).2
  refine ⟨m, hm, ready, e, he, binding.symm.trans js, i, t, law, found, ok.2.2.2 _ law.member, ?_⟩
  obtain ⟨n, _, all, owner⟩ := correct.each_task law.member
  obtain rfl := owner _ law.slot m _ law.origin
  intro j used
  obtain ⟨g, hg, cert⟩ := all j used
  exact ⟨g, hg, cert, cert.emitted ok ho ready⟩

theorem EmittedCorrect.guard (ok : EmittedCorrect ms outputs entry)
    (hm : m ∈ ms) (hh : h ∈ m.headers) (pred : h.predicate = true) :
    ∃ o ∈ outputs, m.Emits o ∧ ∃ i, DeclarationLaw ms m h i (.guard i) ∧
      EmittedAt outputs m o h i ∧
      ∃ p, predicateAt ms i = some p ∧ predicateEmitted ms outputs i = some p ∧ ValidGuard p := by
  obtain ⟨i, law, p, found, valid⟩ := (ok.1.correct_iff.mp ok).guard hm hh pred
  obtain ⟨o, ho, ready⟩ := ok.1.output hm
  exact ⟨o, ho, ready, i, law, law.emitted ok ho ready, p, found,
    (ok.1.predicate_eq i).trans found, valid⟩

theorem EmittedTyped.implementation (ok : EmittedTyped ms outputs entry)
    (hm : m ∈ ms) (hh : h ∈ m.headers)
    (ordinary : h.predicate = false) (base : suffix.isSuffixOf h.name = false) :
    ∃ o ∈ outputs, m.Emits o ∧ ∃ i j, DeclarationLaw ms m h i (.pair i j) ∧
      EmittedAt outputs m o h i ∧
      (∃ s ∈ m.headers, s.name = h.name ++ suffix ∧ DeclarationLaw ms m s j (.pair i j) ∧
        EmittedAt outputs m o s j) ∧
      ∃ ps k, signatureOf ms i = some (ps, k) ∧ signatureOf ms j = some (ps ++ [k], .bool) ∧
        (∃ args, Inputs ps args) ∧
        ∀ args, Inputs ps args → ∃ v, Inputs [k] [v] ∧ Returns ms i j args v ∧
          ReturnsEmitted ms outputs i j args v ∧
          ∀ w, invokeEmitted ms outputs i args = some (.ok w) → v = w := by
  have emitted := ok.1.1
  obtain ⟨o, ho, ready⟩ := emitted.output hm
  obtain ⟨i, j, body, ⟨s, hs, name, spec⟩, ps, k, sig, post, inhabited, run⟩ :=
    (emitted.typed_iff.mp ok).implementation hm hh ordinary base
  refine ⟨o, ho, ready, i, j, body, body.emitted ok.1 ho ready,
    ⟨s, hs, name, spec, spec.emitted ok.1 ho ready⟩, ps, k, sig, post, inhabited, ?_⟩
  intro args inputs
  obtain ⟨v, valid, result, only⟩ := run args inputs
  exact ⟨v, valid, result, emitted.returns_iff.mpr result,
    fun w call => only w ((emitted.invoke_eq _ _).symm.trans call)⟩

end Source.Project
