import EcmaSource
import TotalSpecification

/- Compare postconditions even on candidates that an implementation
   never returns. A JS boolean must arise from a Boolean source result,
   not from an unrelated union whose payload happens to be a boolean. -/
namespace ECMA
open Primitive Coverage Source.Scalar

variable {p : Program} {text : List Nat} {ds : List Decl} {i j : Nat}
  {args : List Datum} {vs : List Value} {c : Completion} {ps : List Kind} {k : Kind}
  {x y : Datum} {b : Bool}

def Responds (p : Program) (i : Nat) (args : List Datum) (c : Completion) :=
  ∃ vs, args.mapM value = some vs ∧ Applies p i vs c

theorem Responds.unique (a : Responds p i args c) (b : Responds p i args d) : c = d := by
  obtain ⟨_, h, r⟩ := a
  obtain ⟨_, k, s⟩ := b
  obtain rfl := Option.some.inj (h.symm.trans k)
  exact r.unique s

theorem Mirrors.response (h : Mirrors p text ds i args) :
    Responds p i args c ↔ (Source.Scalar.invoke text ds i args).bind completion = some c := by
  obtain ⟨vs, _, d, converted, result, out, js⟩ := h
  rw [result, Option.bind_some, out]
  constructor
  · intro run; exact congrArg some (Responds.unique ⟨vs, converted, js⟩ run)
  · intro same; cases same; exact ⟨vs, converted, js⟩

private theorem bool_body {f : Source.Scalar.Function} {fs : Library} {name : Ident}
    {term : Typed Unit} {v : Datum}
    (sig : f.result = .bool) (body : f.build fs ds name args = some term)
    (run : term.observe () = .ok v) (bit : value v = some (.bool b)) : v = .bool b := by
  obtain ⟨env, _, code⟩ := Option.bind_eq_some_iff.mp body
  simp only [Source.Scalar.Function.bodyIn, sig] at code
  split at code
  · obtain ⟨u, _, val⟩ := Option.bind_eq_some_iff.mp code
    cases u <;> cases val
    simp only [Typed.observe] at run
    generalize Term.execute _ = answer at run
    cases answer <;> cases run
    cases bit
  · obtain ⟨e, _, ok⟩ := Option.bind_eq_some_iff.mp code
    cases e <;> simp [Kind.runtime, _root_.guard, Typed.kind] at ok <;> cases ok
    simp only [Typed.observe] at run
    generalize Term.execute _ = answer at run
    cases answer <;> cases run
    cases bit
    rfl

theorem bool_result {v : Datum} (sig : signatureOf text ds j = some (ps, .bool))
    (run : Source.Scalar.invoke text ds j args = some (.ok v)) (bit : value v = some (.bool b)) :
    v = .bool b := by
  obtain ⟨fs, lib, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨f, found, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨term, body, run⟩ := Option.bind_eq_some_iff.mp run
  have result : f.result = .bool := by
    simp [signatureOf, Source.Scalar.read, lib, found] at sig
    exact sig.2
  exact bool_body result body (Option.some.inj run) bit

theorem Mirrors.boolean (h : Mirrors p text ds j args)
    (sig : signatureOf text ds j = some (ps, .bool)) :
    Responds p j args (.ok (.bool b)) ↔
      Source.Scalar.invoke text ds j args = some (.ok (.bool b)) := by
  rw [h.response]
  constructor
  · intro bit
    obtain ⟨r, run, mapped⟩ := Option.bind_eq_some_iff.mp bit
    cases r with
    | ok v =>
      obtain ⟨x, hx, eq⟩ := Option.map_eq_some_iff.mp mapped
      cases eq
      rwa [bool_result sig run hx] at run
    | error f => cases f <;> cases mapped
  · intro run; rw [run]; rfl

theorem Mirrors.throws (h : Mirrors p text ds j args) :
    Responds p j args (.error .rangeError) ↔
      ∃ f, RangeFault f ∧ Source.Scalar.invoke text ds j args = some (.error f) := by
  rw [h.response]
  constructor
  · intro failed
    obtain ⟨r, run, mapped⟩ := Option.bind_eq_some_iff.mp failed
    cases r with
    | ok v =>
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp mapped
      cases eq
    | error f => exact ⟨f, (completion_fault.mp mapped).1, run⟩
  · rintro ⟨f, cause, run⟩
    rw [run, Option.bind_some]
    exact completion_fault.mpr ⟨cause, rfl⟩

theorem Matches.post_iff (h : Matches p text ds) (member : Task.pair i j ∈ Source.tasks ds)
    (post : signatureOf text ds j = some (ps, .bool)) (valid : Inputs ps args) :
    Responds p j args (.ok (.bool b)) ↔
      Source.Scalar.invoke text ds j args = some (.ok (.bool b)) :=
  ((h.pair member).2.inputs post valid).boolean post

def TotalPost (p : Program) (text : List Nat) (ds : List Decl) (j : Nat) :=
  ∃ ps, signatureOf text ds j = some (ps, .bool) ∧
    ∀ args, Inputs ps args → ∃ b, Responds p j args (.ok (.bool b))

theorem Matches.total_post_iff (h : Matches p text ds) (member : Task.pair i j ∈ Source.tasks ds) :
    TotalPost p text ds j ↔ Source.Scalar.TotalPost text ds j := by
  constructor
  · rintro ⟨_, post, answers⟩
    refine ⟨_, post, ?_⟩
    intro xs valid
    obtain ⟨b, run⟩ := answers _ valid
    exact ⟨b, (h.post_iff member post valid).mp run⟩
  · rintro ⟨_, post, answers⟩
    refine ⟨_, post, ?_⟩
    intro xs valid
    obtain ⟨b, run⟩ := answers _ valid
    exact ⟨b, (h.post_iff member post valid).mpr run⟩

theorem Matches.total_post (h : Matches p text ds) (total : Source.TotalSpecifications text)
    (member : Task.pair i j ∈ Source.tasks ds) : TotalPost p text ds j :=
  (h.total_post_iff member).mpr (total.post h.source member)

theorem Matches.exact_result (h : Matches p text ds) (unique : Source.UniquelySpecified text)
    (member : Task.pair i j ∈ Source.tasks ds)
    (body : signatureOf text ds i = some (ps, k)) (valid : Inputs ps args) :
    ∃ v, Inputs [k] [v] ∧ Returns p i j args v ∧
      ∀ w, Inputs [k] [w] → (Responds p j (args ++ [w]) (.ok (.bool true)) ↔ v = w) := by
  obtain ⟨_, _, same, post, _⟩ := unique.1.results h.source member
  cases same.symm.trans body
  obtain ⟨v, domain, returned, check⟩ := unique.exact_result h.source member _ _ body _ valid
  refine ⟨v, domain, h.returns member body post valid domain returned, ?_⟩
  exact fun w ok => (h.post_iff member post (valid.append ok)).trans (check w ok)

theorem Matches.exact_decision (h : Matches p text ds) (unique : Source.UniquelySpecified text)
    (total : Source.TotalSpecifications text) (member : Task.pair i j ∈ Source.tasks ds)
    (body : signatureOf text ds i = some (ps, k)) (valid : Inputs ps args) :
    ∃ v, Inputs [k] [v] ∧ Returns p i j args v ∧
      ∀ w, Inputs [k] [w] → ∀ b,
        (Responds p j (args ++ [w]) (.ok (.bool b)) ↔ (b = true ↔ v = w)) := by
  obtain ⟨_, _, same, post, _⟩ := total.1.results h.source member
  cases same.symm.trans body
  obtain ⟨v, domain, returned, check⟩ := Source.exact_decision unique total h.source member body valid
  refine ⟨v, domain, h.returns member body post valid domain returned, ?_⟩
  exact fun w ok bit => (h.post_iff member post (valid.append ok)).trans (check w ok bit)

-- Tag removal is injective at a fixed declared result type. Two tags
-- that would both erase to the same payload cannot inhabit that type.
theorem value_eq_iff {u v : Value} (hx : Inputs [k] [x]) (hy : Inputs [k] [y])
    (converted : value x = some u) (other : value y = some v) : x = y ↔ u = v := by
  constructor
  · rintro rfl; exact Option.some.inj (converted.symm.trans other)
  · rintro rfl
    cases hx <;> cases hy <;> cases converted <;> cases other <;> rfl

theorem Responds.append {u : Value} (prefixValues : args.mapM value = some vs)
    (converted : value x = some u) :
    Responds p j (args ++ [x]) c ↔ Applies p j (vs ++ [u]) c := by
  have all : (args ++ [x]).mapM value = some (vs ++ [u]) := by
    simp [List.mapM_append, prefixValues, converted]
  constructor
  · rintro ⟨_, hs, run⟩
    obtain rfl := Option.some.inj (hs.symm.trans all)
    exact run
  · exact fun run => ⟨_, all, run⟩

theorem Mirrors.last_value (h : Mirrors p text ds j (args ++ [x]))
    (prefixValues : args.mapM value = some vs) : ∃ u, value x = some u := by
  obtain ⟨_, _, _, hs, _⟩ := h
  cases hv : value x with
  | some u => exact ⟨u, rfl⟩
  | none => simp [List.mapM_append, prefixValues, hv] at hs

-- Both the actual value and the arbitrary candidate here are JS values.
-- The equality compares full payloads, including signed zeros. It need
-- not agree with JavaScript's strict equality on Number.
theorem Matches.js_decision (h : Matches p text ds) (unique : Source.UniquelySpecified text)
    (total : Source.TotalSpecifications text) (member : Task.pair i j ∈ Source.tasks ds)
    (body : signatureOf text ds i = some (ps, k)) (valid : Inputs ps args) :
    ∃ vs x, args.mapM value = some vs ∧ Applies p i vs (.ok x) ∧
      ∀ w, Inputs [k] [w] → ∃ y, value w = some y ∧
        ∀ b, (Applies p j (vs ++ [y]) (.ok (.bool b)) ↔ (b = true ↔ x = y)) := by
  obtain ⟨_, _, same, post, _⟩ := total.1.results h.source member
  cases same.symm.trans body
  obtain ⟨v, hv, ⟨vs, x, hs, hx, run, _⟩, law⟩ :=
    h.exact_decision unique total member body valid
  refine ⟨vs, x, hs, run, ?_⟩
  intro w hw
  obtain ⟨y, hy⟩ := ((h.pair member).2.inputs post (valid.append hw)).last_value hs
  refine ⟨y, hy, ?_⟩
  intro bit
  rw [← Responds.append hs hy, law w hw bit, value_eq_iff hv hw hx hy]

def SingleValued (p : Program) (text : List Nat) (ds : List Decl) (i j : Nat) :=
  ∀ ps k, signatureOf text ds i = some (ps, k) →
    ∀ args, Inputs ps args → ∀ x y, Inputs [k] [x] → Inputs [k] [y] →
      Responds p j (args ++ [x]) (.ok (.bool true)) →
      Responds p j (args ++ [y]) (.ok (.bool true)) → x = y

theorem Matches.single_valued (h : Matches p text ds) (unique : Source.UniquelySpecified text)
    (member : Task.pair i j ∈ Source.tasks ds) : SingleValued p text ds i j := by
  intro ps k body args valid x y hx hy first second
  obtain ⟨_, _, _, law⟩ := h.exact_result unique member body valid
  exact ((law x hx).mp first).symm.trans ((law y hy).mp second)

theorem Matches.ambiguous (h : Matches p text ds) (member : Task.pair i j ∈ Source.tasks ds)
    (bad : Source.Scalar.Ambiguous text ds i j args x y) :
    ¬ SingleValued p text ds i j ∧
      ∃ vs u v, args.mapM value = some vs ∧ value x = some u ∧ value y = some v ∧ u ≠ v ∧
        Applies p j (vs ++ [u]) (.ok (.bool true)) ∧
        Applies p j (vs ++ [v]) (.ok (.bool true)) := by
  obtain ⟨ps, k, body, post, valid, hx, hy, one, two, different⟩ := bad
  have a := (h.post_iff member post (valid.append hx) (b := true)).mpr one
  have b := (h.post_iff member post (valid.append hy) (b := true)).mpr two
  refine ⟨fun unique => different (unique ps k body args valid x y hx hy a b), ?_⟩
  obtain ⟨left, right⟩ := h.pair member
  obtain ⟨vs, _, _, converted, _⟩ := left.inputs body valid
  obtain ⟨u, hu⟩ := (right.inputs post (valid.append hx)).last_value converted
  obtain ⟨v, hv⟩ := (right.inputs post (valid.append hy)).last_value converted
  exact ⟨vs, u, v, converted, hu, hv, mt (value_eq_iff hx hy hu hv).mpr different,
    (Responds.append converted hu).mp a, (Responds.append converted hv).mp b⟩

theorem Matches.post_fault {f : Fault} (h : Matches p text ds)
    (member : Task.pair i j ∈ Source.tasks ds)
    (bad : Source.Scalar.PostFault text ds j args f) :
    RangeFault f ∧ Responds p j args (.error .rangeError) ∧ ¬ TotalPost p text ds j := by
  have refuted : ¬ TotalPost p text ds j := mt (h.total_post_iff member).mp bad.refutes
  obtain ⟨_, post, valid, failed⟩ := bad
  obtain ⟨cause, vs, converted, thrown⟩ := ((h.pair member).2.inputs post valid).failure failed
  exact ⟨cause, ⟨vs, converted, thrown⟩, refuted⟩

def Callable (p : Program) (text : List Nat) (ds : List Decl) (i : Nat) :=
  ∃ ps k, signatureOf text ds i = some (ps, k) ∧ (∃ args, Inputs ps args) ∧
    ∀ args, Inputs ps args → ∃ v x, Inputs [k] [v] ∧ value v = some x ∧
      Responds p i args (.ok x) ∧ ∀ c, Responds p i args c → c = .ok x

def DeclarationTotal (p : Program) (text : List Nat) (ds : List Decl) (d : Decl) :=
  if d.predicate then CorrectGuard p text ds d.id else Callable p text ds d.id

theorem Function.callable (h : Function p text ds i) (total : Source.Scalar.Callable text ds i) :
    Callable p text ds i := by
  obtain ⟨ps, k, sig, inhabited, law⟩ := total
  refine ⟨ps, k, sig, inhabited, ?_⟩
  intro args valid
  obtain ⟨v, range, run, _⟩ := law _ valid
  obtain ⟨vs, x, converted, result, steps⟩ := (h.inputs sig valid).success run
  have answer : Responds p i args (.ok x) := ⟨vs, converted, steps⟩
  exact ⟨v, x, range, result, answer, fun _ other => other.unique answer⟩

-- Requiring total specifications covers every declaration separately,
-- including a private check called with a freely chosen candidate.
theorem Matches.each {d : Decl} (h : Matches p text ds) (total : Source.TotalSpecifications text)
    (hd : d ∈ ds) : DeclarationTotal p text ds d := by
  have ok := h.typed total.1
  have orig := total.each h.source hd
  by_cases flag : d.predicate
  · have member : Task.guard d.id ∈ Source.tasks ds :=
      List.mem_filterMap.mpr ⟨d, hd, by simp [flag]⟩
    rw [DeclarationTotal, ite_eq_left flag]
    exact ok.laws _ member
  rw [DeclarationTotal, ite_eq_right flag]
  rw [Source.DeclarationTotal, ite_eq_right flag] at orig
  obtain ⟨t, member, slot⟩ := List.mem_flatMap.mp ((exact_ids ok.covered _).mpr ⟨d, hd, rfl⟩)
  cases t with
  | pair i j =>
    obtain ⟨left, right⟩ := h.pair member
    simp [slots] at slot
    rcases slot with same | same
    · exact (same.symm ▸ left : Function p text ds d.id).callable orig
    · exact (same.symm ▸ right : Function p text ds d.id).callable orig
  | guard i =>
    obtain ⟨e, he, key, isGuard, _⟩ := ok.covered.2.2.2.2.2 _ member
    obtain rfl := Source.same_declaration ok.covered.2.1 hd he
      ((List.mem_singleton.mp slot).trans key.symm)
    exact (flag isGuard).elim

end ECMA
