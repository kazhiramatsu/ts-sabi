import ProjectProgram

/- Follow a declaration from its own file into the project. The indices
   change when modules are joined. The headers and the pairing between
   each implementation and its postcondition must stay the same. -/
namespace Source.Project
open Primitive Coverage Scalar

variable {ms : List Module} {entry : List Nat} {m : Module} {h : Header}
    {d : Decl} {i : Nat} {t : Task}

theorem Module.header_iff : h ∈ m.headers ↔ ∃ d ∈ m.declarations, header d = h := by
  constructor
  · intro hh
    obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp hh
    exact ⟨h.decl k, List.mem_map.mpr ⟨(h, k), List.mem_zipIdx_iff_getElem?.mpr found, rfl⟩, rfl⟩
  · rintro ⟨_, hd, rfl⟩
    obtain ⟨⟨g, k⟩, mem, rfl⟩ := List.mem_map.mp hd
    exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)

theorem origin_declaration (found : (origins ms)[i]? = some (m, h)) :
    h.decl i ∈ declarations ms :=
  List.mem_map.mpr ⟨((m, h), i), List.mem_zipIdx_iff_getElem?.mpr found, rfl⟩

theorem declaration_origin (hm : m ∈ ms) (hd : d ∈ m.declarations) :
    ∃ i : Nat, (origins ms)[i]? = some (m, header d) :=
  List.mem_iff_getElem?.mp (List.mem_flatMap.mpr ⟨_, hm, List.mem_map.mpr
    ⟨_, Module.header_iff.mpr ⟨d, hd, rfl⟩, rfl⟩⟩)

private theorem find_name {ds : List Decl} {n : List Nat} (distinct : (ds.map Decl.name).Nodup)
    (member : d ∈ ds) (named : d.name = n) :
    ds.find? (fun e => e.name == n) = some d := by
  subst n
  induction ds with
  | nil => cases member
  | cons a ds ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp member with rfl | mem
    · simp
    · have ne : a.name ≠ d.name := fun eq => distinct.1 (List.mem_map.mpr ⟨_, mem, eq.symm⟩)
      exact List.find?_cons_eq_some.mpr (.inr ⟨by simp [ne], ih distinct.2 mem⟩)

structure DeclarationLaw (ms : List Module) (m : Module) (h : Header) (i : Nat) (t : Task) : Prop where
  origin : (origins ms)[i]? = some (m, h)
  declared : h.decl i ∈ declarations ms
  unique : ∀ d ∈ declarations ms, d.name = h.name → d = h.decl i
  member : t ∈ tasks (declarations ms)
  slot : i ∈ slots t
  linked : Coverage.Linked (declarations ms) t
  law : Law ms t
  only : ∀ u ∈ tasks (declarations ms), i ∈ slots u → u = t
  same_file : ∀ j ∈ slots t, ∃ d ∈ m.declarations,
    (origins ms)[j]? = some (m, header d) ∧ (header d).decl j ∈ declarations ms

-- Global name uniqueness determines the owning file, the complete
-- source header, the project index and the obligation.
theorem DeclarationLaw.same_name {m' : Module} {h' : Header} {j : Nat} {u : Task}
    (one : DeclarationLaw ms m h i t) (two : DeclarationLaw ms m' h' j u)
    (name : h.name = h'.name) : m = m' ∧ h = h' ∧ i = j ∧ t = u := by
  have ids : i = j := congrArg Decl.id (two.unique _ one.declared name)
  subst j
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (one.origin.symm.trans two.origin))
  exact ⟨rfl, rfl, rfl, two.only _ one.member one.slot⟩

private theorem certify (ok : ProgramCorrect ms entry)
    (source : (origins ms)[i]? = some (m, h)) (member : t ∈ tasks (declarations ms))
    (slot : i ∈ slots t)
    (same : ∀ j ∈ slots t, ∃ d ∈ m.declarations, (origins ms)[j]? = some (m, header d)) :
    DeclarationLaw ms m h i t := by
  obtain ⟨_, ⟨_, _, names, distinct, _, linked⟩, laws⟩ := ok
  have declared := origin_declaration source
  refine ⟨source, declared, ?_, member, slot, linked _ member, laws _ member,
    fun _ hu used => task_unique distinct hu member used slot, ?_⟩
  · intro d hd eq
    exact Option.some.inj ((find_name names hd eq).symm.trans (find_name names declared rfl))
  · intro j used
    obtain ⟨d, hd, found⟩ := same j used
    exact ⟨d, hd, found, origin_declaration found⟩

theorem ProgramCorrect.each_declaration (ok : ProgramCorrect ms entry)
    (hm : m ∈ ms) (hd : d ∈ m.declarations) :
    ∃ i t, DeclarationLaw ms m (header d) i t := by
  have valid := ok.1.linked.valid hm
  obtain ⟨u, _, slot, paired, _⟩ := valid.local_task hd
  cases u with
  | guard k =>
    obtain ⟨f, hf, rfl, pred, _⟩ := paired
    obtain rfl := same_declaration valid.covered.2.1 hd hf (List.mem_singleton.mp slot)
    obtain ⟨i, source⟩ := declaration_origin hm hd
    refine ⟨i, .guard i, certify ok source ?_ List.mem_cons_self ?_⟩
    · exact List.mem_filterMap.mpr ⟨_, origin_declaration source,
        by simp only [Header.decl, header, pred, ite_true]⟩
    · intro j used
      obtain rfl := List.mem_singleton.mp used
      exact ⟨_, hd, source⟩
  | pair k l =>
    obtain ⟨f, hf, rfl, ordinary, base, s, hs, rfl, _, post, _⟩ := paired
    obtain ⟨i, body⟩ := declaration_origin hm hf
    obtain ⟨j, spec⟩ := declaration_origin hm hs
    have member : Task.pair i j ∈ tasks (declarations ms) := by
      have found := find_name ok.2.1.2.2.1 (origin_declaration spec) post
      refine List.mem_filterMap.mpr ⟨_, origin_declaration body, ?_⟩
      simp only [Header.decl, header, ordinary, base, Bool.false_eq_true, ite_false, found,
        Option.map_some]
    have same : ∀ k ∈ slots (.pair i j),
        ∃ e ∈ m.declarations, (origins ms)[k]? = some (m, header e) := by
      intro k used
      simp [slots] at used
      rcases used with rfl | rfl
      · exact ⟨_, hf, body⟩
      · exact ⟨_, hs, spec⟩
    simp [slots] at slot
    rcases slot with left | right
    · obtain rfl := same_declaration valid.covered.2.1 hd hf left
      exact ⟨_, _, certify ok body member List.mem_cons_self same⟩
    · obtain rfl := same_declaration valid.covered.2.1 hd hs right
      exact ⟨_, _, certify ok spec member (by simp [slots]) same⟩

theorem ProgramCorrect.each_header (ok : ProgramCorrect ms entry)
    (hm : m ∈ ms) (hh : h ∈ m.headers) :
    ∃ i t, DeclarationLaw ms m h i t := by
  obtain ⟨d, hd, rfl⟩ := Module.header_iff.mp hh
  exact ok.each_declaration hm hd

theorem ProgramCorrect.guard (ok : ProgramCorrect ms entry)
    (hm : m ∈ ms) (hh : h ∈ m.headers) (pred : h.predicate = true) :
    ∃ i, DeclarationLaw ms m h i (.guard i) ∧
      ∃ p, predicateAt ms i = some p ∧ ValidGuard p := by
  obtain ⟨i, t, cert⟩ := ok.each_header hm hh
  have member : Task.guard i ∈ tasks (declarations ms) :=
    List.mem_filterMap.mpr ⟨_, cert.declared, by simp only [Header.decl, pred, ite_true]⟩
  obtain rfl := cert.only _ member List.mem_cons_self
  exact ⟨_, cert, cert.law⟩

-- Only the predicate flag and spelling of the local header are needed
-- to select an implementation, including a private or arrow binding.
theorem ProgramCorrect.implementation (ok : ProgramCorrect ms entry)
    (hm : m ∈ ms) (hh : h ∈ m.headers)
    (ordinary : h.predicate = false) (base : suffix.isSuffixOf h.name = false) :
    ∃ i j, DeclarationLaw ms m h i (.pair i j) ∧
      ∃ s ∈ m.headers, s.name = h.name ++ suffix ∧ DeclarationLaw ms m s j (.pair i j) := by
  obtain ⟨i, t, cert⟩ := ok.each_header hm hh
  have ids := ok.2.1.2.1
  have slot := cert.slot
  cases t with
  | guard k =>
    obtain ⟨d, hd, key, pred, _⟩ := cert.linked
    obtain rfl := same_declaration ids hd cert.declared (key.trans (List.mem_singleton.mp slot).symm)
    exact Bool.noConfusion (ordinary.symm.trans pred)
  | pair k j =>
    obtain ⟨f, hf, body, _, _, s, hs, spec, _, name, _⟩ := cert.linked
    simp [slots] at slot
    rcases slot with rfl | post
    · obtain ⟨d, hd, found, declared⟩ := cert.same_file j (by simp [slots])
      obtain rfl := same_declaration ids hf cert.declared body
      obtain rfl := same_declaration ids hs declared spec
      refine ⟨_, _, cert, header d, Module.header_iff.mpr ⟨_, hd, rfl⟩, name,
        certify ok found cert.member (by simp [slots]) ?_⟩
      intro k used
      obtain ⟨e, he, source, _⟩ := cert.same_file k used
      exact ⟨_, he, source⟩
    · obtain rfl := same_declaration ids hs cert.declared (spec.trans post.symm)
      have ends : suffix.isSuffixOf h.name = true := List.isSuffixOf_iff_suffix.mpr
        ⟨f.name, name.symm⟩
      exact Bool.noConfusion (base.symm.trans ends)

theorem TypedProgram.implementation (ok : TypedProgram ms entry)
    (hm : m ∈ ms) (hh : h ∈ m.headers)
    (ordinary : h.predicate = false) (base : suffix.isSuffixOf h.name = false) :
    ∃ i j, DeclarationLaw ms m h i (.pair i j) ∧
      (∃ s ∈ m.headers, s.name = h.name ++ suffix ∧ DeclarationLaw ms m s j (.pair i j)) ∧
      ∃ ps k, signatureOf ms i = some (ps, k) ∧ signatureOf ms j = some (ps ++ [k], .bool) ∧
        (∃ args, Inputs ps args) ∧
        ∀ args, Inputs ps args → ∃ v, Inputs [k] [v] ∧ Returns ms i j args v ∧
          ∀ w, invoke ms i args = some (.ok w) → v = w := by
  obtain ⟨i, j, body, spec⟩ := ok.1.implementation hm hh ordinary base
  obtain ⟨ps, k, sig, inhabited, run⟩ := ok.2 i j body.member
  obtain ⟨_, _, same, post, _⟩ := body.law
  rw [sig] at same
  cases same
  exact ⟨i, j, body, spec, ps, k, sig, post, inhabited, run⟩

end Source.Project
