import ProjectClient

/- A comparison matches implementations and type guards by name. An
   entry point can move, a helper can move to a different module and the
   dependency graph can change. A public comparison separately tracks the
   exports of the selected entry module in each project. -/
namespace Source.Project
open Primitive Coverage Comparison Scalar Client

def entryExportsBy (read : Module → List (List Nat)) (ms : List Module) (entry : List Nat) :=
  ms.flatMap fun m => if m.name = entry then read m else []

def entryExports := entryExportsBy Module.exports

def PreservesExports (ms : List Module) (entry : List Nat) (ns : List Module) (other : List Nat) :=
  ∀ n ∈ entryExports ms entry, n ∈ entryExports ns other

instance (ms : List Module) (entry : List Nat) (ns : List Module) (other : List Nat) :
    Decidable (PreservesExports ms entry ns other) := by
  unfold PreservesExports
  infer_instance

variable {ms ns ps : List Module} {entry other last n : List Nat}
    {text next : List Nat} {ds es : List Decl} {q : Request} {events : History}

theorem entryExportsBy_iff (read : Module → List (List Nat)) :
    n ∈ entryExportsBy read ms entry ↔ ∃ m ∈ ms, m.name = entry ∧ n ∈ read m := by
  simp [entryExportsBy, apply_ite (fun l => n ∈ l)]

theorem exposed_iff : exposed ms entry q = true ↔ requestName q ∈ entryExports ms entry :=
  (exposedBy_iff Module.exports).trans (entryExportsBy_iff Module.exports).symm

theorem PreservesExports.missing (old : n ∈ entryExports ms entry)
    (lost : n ∉ entryExports ns other) :
    ¬ PreservesExports ms entry ns other := fun h => lost (h _ old)

theorem PreservesExports.trans (kept : PreservesExports ms entry ns other)
    (next : PreservesExports ns other ps last) : PreservesExports ms entry ps last :=
  fun name h => next name (kept name h)

theorem PreservesExports.requests (kept : PreservesExports ms entry ns other)
    (visible : exposed ms entry q = true) : exposed ns other q = true :=
  exposed_iff.mpr (kept _ (exposed_iff.mp visible))

theorem PreservesExports.history (kept : PreservesExports ms entry ns other)
    (visible : Public ms entry events) : Public ns other events :=
  fun step member => kept.requests (visible step member)

def version (ms : List Module) : Version := ⟨assemble ms, declarations ms⟩

theorem Checked.version_eq (x : Checked ms entry text ds) : version ms = ⟨text, ds⟩ := by
  rw [version, x.formed, x.locations]

namespace Versions

-- The two evaluators may use different slots for the same named task.
-- Both source modules and their emitted modules provide these operations.
structure Execution where
  call : Nat → List Datum → Option (Except Fault Datum)
  test : Nat → Option Predicate

def source (ms : List Module) : Execution := ⟨invoke ms, predicateAt ms⟩

def Same (ms ns : List Module) (a b : Execution) : Task → Task → Prop
  | .pair i _, .pair k _ => ∃ params r,
      signatureOf ms i = some (params, r) ∧ signatureOf ns k = some (params, r) ∧
      ∀ xs, Inputs params xs → a.call i xs = b.call k xs
  | .guard i, .guard k => ∃ p q, a.test i = some p ∧ b.test k = some q ∧
      ∀ x, observation p x = observation q x
  | _, _ => False

-- Quantify over all typed candidate results, including those that
-- neither implementation actually returns.
def Retains (ms ns : List Module) (a b : Execution) : Task → Task → Prop
  | .pair i j, .pair k l => ∃ params r,
      signatureOf ms i = some (params, r) ∧ signatureOf ns k = some (params, r) ∧
      ∀ xs, Inputs params xs → ∀ v, Inputs [r] [v] →
        b.call l (xs ++ [v]) = some (.ok (.bool true)) →
        a.call j (xs ++ [v]) = some (.ok (.bool true))
  | .guard i, .guard k => Same ms ns a b (.guard i) (.guard k)
  | _, _ => False

def Matches (a b : Version) (law : Task → Task → Prop) :=
  ∀ name t, Named a t name → ∃ u, Named b u name ∧ law t u

def Equivalent (ms : List Module) (entry : List Nat) (ns : List Module) (other : List Nat) :=
  TypedProgram ms entry ∧ TypedProgram ns other ∧
    Matches (version ms) (version ns) (Same ms ns (source ms) (source ns)) ∧
    Matches (version ns) (version ms) (Same ns ms (source ns) (source ms))

def Refines (ms : List Module) (entry : List Nat) (ns : List Module) (other : List Nat) :=
  TypedProgram ms entry ∧ TypedProgram ns other ∧
    Matches (version ms) (version ns) (Retains ms ns (source ms) (source ns))

def PublicEquivalent (ms : List Module) (entry : List Nat) (ns : List Module) (other : List Nat) :=
  Equivalent ms entry ns other ∧ PreservesExports ms entry ns other ∧
    PreservesExports ns other ms entry

def PublicRefines (ms : List Module) (entry : List Nat) (ns : List Module) (other : List Nat) :=
  Refines ms entry ns other ∧ PreservesExports ms entry ns other

end Versions

variable {t u : Task}

theorem Checked.same_iff (x : Checked ms entry text ds) (z : Checked ns other next es)
    (ht : t ∈ tasks ds) (hu : u ∈ tasks es) :
    Versions.Same ms ns (Versions.source ms) (Versions.source ns) t u ↔
      Comparison.Same ⟨text, ds⟩ ⟨next, es⟩ t u := by
  cases t <;> cases u <;> try rfl
  · simp only [Versions.Same, Versions.source, Comparison.Same, x.predicate_eq ht, z.predicate_eq hu,
      guard_observation]
  · simp only [Versions.Same, Versions.source, Comparison.Same, x.signature_eq, z.signature_eq,
      x.invoke_eq, z.invoke_eq]

theorem Checked.retains_iff (x : Checked ms entry text ds) (z : Checked ns other next es)
    (ht : t ∈ tasks ds) (hu : u ∈ tasks es) :
    Versions.Retains ms ns (Versions.source ms) (Versions.source ns) t u ↔
      Comparison.Retains ⟨text, ds⟩ ⟨next, es⟩ t u := by
  cases t <;> cases u <;> try rfl
  · exact x.same_iff z ht hu
  · simp only [Versions.Retains, Versions.source, Comparison.Retains, Allows,
      x.signature_eq, z.signature_eq, x.invoke_eq, z.invoke_eq]

private theorem matches_iff {a b : Version} {P Q : Task → Task → Prop}
    (laws : ∀ {s t}, s ∈ tasks a.ds → t ∈ tasks b.ds → (P s t ↔ Q s t)) :
    Versions.Matches a b P ↔ Versions.Matches a b Q := by
  constructor
  · intro old name s hs
    obtain ⟨v, hv, law⟩ := old name s hs
    exact ⟨v, hv, (laws hs.1 hv.1).mp law⟩
  · intro new name s hs
    obtain ⟨v, hv, law⟩ := new name s hs
    exact ⟨v, hv, (laws hs.1 hv.1).mpr law⟩

theorem Checked.equivalent_iff (x : Checked ms entry text ds) (z : Checked ns other next es) :
    Versions.Equivalent ms entry ns other ↔ Source.Equivalent text next := by
  rw [Versions.Equivalent, x.typed_iff, z.typed_iff, x.version_eq, z.version_eq,
    matches_iff (a := ⟨text, ds⟩) (b := ⟨next, es⟩) (x.same_iff z),
    matches_iff (a := ⟨next, es⟩) (b := ⟨text, ds⟩) (z.same_iff x)]
  constructor
  · rintro ⟨va, vb, f, g⟩
    exact ⟨ds, es, ⟨va, x.canonical⟩, ⟨vb, z.canonical⟩, f, g⟩
  · intro h
    obtain ⟨va, vb, f⟩ := h.includes (a := ⟨text, ds⟩) (b := ⟨next, es⟩) x.canonical z.canonical
    exact ⟨va.1, vb.1, f,
      (h.symm.includes (a := ⟨next, es⟩) (b := ⟨text, ds⟩) z.canonical x.canonical).2.2⟩

theorem Checked.refines_iff (x : Checked ms entry text ds) (z : Checked ns other next es) :
    Versions.Refines ms entry ns other ↔ Source.Refines next text := by
  rw [Versions.Refines, x.typed_iff, z.typed_iff, x.version_eq, z.version_eq,
    matches_iff (a := ⟨text, ds⟩) (b := ⟨next, es⟩) (x.retains_iff z)]
  constructor
  · rintro ⟨va, vb, f⟩
    exact ⟨ds, es, ⟨va, x.canonical⟩, ⟨vb, z.canonical⟩, f⟩
  · intro h
    obtain ⟨va, vb, f⟩ := h.extension (a := ⟨text, ds⟩) (b := ⟨next, es⟩) x.canonical z.canonical
    exact ⟨va.1, vb.1, f⟩

namespace Versions

def Exported (ms : List Module) (entry : List Nat) (t : Task) (name : List Nat) :=
  Named (version ms) t name ∧ name ∈ entryExports ms entry

theorem Matches.public {law : Task → Task → Prop}
    (matched : Matches (version ms) (version ns) law) (kept : PreservesExports ms entry ns other)
    (old : Exported ms entry t n) : ∃ u, Exported ns other u n ∧ law t u := by
  obtain ⟨u, named, holds⟩ := matched _ _ old.1
  exact ⟨u, ⟨named, kept _ old.2⟩, holds⟩

theorem PublicEquivalent.forward (h : PublicEquivalent ms entry ns other)
    (old : Exported ms entry t n) :
    ∃ u, Exported ns other u n ∧ Same ms ns (source ms) (source ns) t u :=
  Matches.public h.1.2.2.1 h.2.1 old

theorem PublicEquivalent.backward (h : PublicEquivalent ms entry ns other)
    (new : Exported ns other u n) :
    ∃ t, Exported ms entry t n ∧ Same ns ms (source ns) (source ms) u t :=
  Matches.public h.1.2.2.2 h.2.2 new

theorem PublicRefines.forward (h : PublicRefines ms entry ns other)
    (old : Exported ms entry t n) :
    ∃ u, Exported ns other u n ∧ Retains ms ns (source ms) (source ns) t u :=
  Matches.public h.1.2.2 h.2 old

-- Equality of observations covers both the domain and all valid answers.
theorem Same.guard {i j : Nat} {a b : Execution}
    (h : Same ms ns a b (.guard i) (.guard j))
    {p : Predicate} {v : Value} (read : a.test i = some p)
    (valid : accepts p.domain v.tag) :
    ∃ q answer, b.test j = some q ∧ accepts q.domain v.tag ∧
      (callGuard p v).run = some answer ∧ (callGuard q v).run = some answer := by
  obtain ⟨_, q, one, two, same⟩ := h
  rw [read] at one
  cases one
  obtain ⟨domain, eq⟩ := (guard_observation p q).mpr same
  refine ⟨q, eval v.tag p.body, two, (domain _).mp valid, Outcome.run_ret _, ?_⟩
  rw [eq _ valid]
  exact Outcome.run_ret _

variable {params : List Kind} {r : Kind} {xs : List Datum} {i j : Nat}

private theorem returned (ok : TypedProgram ms entry)
    (mem : Task.pair i j ∈ tasks (declarations ms))
    (sig : signatureOf ms i = some (params, r)) (valid : Inputs params xs) :
    ∃ v, Inputs [r] [v] ∧ Returns ms i j xs v := by
  obtain ⟨_, _, read, _, total⟩ := ok.2 i j mem
  rw [sig] at read
  cases read
  obtain ⟨v, typed, result, _⟩ := total xs valid
  exact ⟨v, typed, result⟩

theorem PublicEquivalent.call (h : PublicEquivalent ms entry ns other)
    (old : Exported ms entry (.pair i j) n)
    (sig : signatureOf ms i = some (params, r)) (valid : Inputs params xs) :
    ∃ k l v, Exported ns other (.pair k l) n ∧
      signatureOf ns k = some (params, r) ∧ Inputs [r] [v] ∧
      Returns ms i j xs v ∧ Returns ns k l xs v := by
  obtain ⟨u, new, law⟩ := h.forward old
  cases u with
  | guard => contradiction
  | pair k l =>
    obtain ⟨_, _, first, second, agree⟩ := law
    rw [sig] at first
    cases first
    obtain ⟨v, typed, one⟩ := returned h.1.1 old.1.1 sig valid
    obtain ⟨_, _, two⟩ := returned h.1.2.1 new.1.1 second valid
    have eq : invoke ms i xs = invoke ns k xs := agree xs valid
    rw [one.1, two.1] at eq
    cases eq
    exact ⟨k, l, v, new, second, typed, one, two⟩

theorem PublicRefines.call (h : PublicRefines ms entry ns other)
    (old : Exported ms entry (.pair i j) n)
    (sig : signatureOf ms i = some (params, r)) (valid : Inputs params xs) :
    ∃ k l v, Exported ns other (.pair k l) n ∧
      signatureOf ns k = some (params, r) ∧ Inputs [r] [v] ∧ Returns ns k l xs v ∧
      invoke ms j (xs ++ [v]) = some (.ok (.bool true)) := by
  obtain ⟨u, new, law⟩ := h.forward old
  cases u with
  | guard => contradiction
  | pair k l =>
    obtain ⟨_, _, first, second, retained⟩ := law
    rw [sig] at first
    cases first
    obtain ⟨v, typed, ok⟩ := returned h.1.2.1 new.1.1 second valid
    exact ⟨k, l, v, new, second, typed, ok, retained xs valid v typed ok.2⟩

variable {output : Kind} {c : Client} {goal : Property} {y : Datum}

-- The proof of a caller can constrain its future requests using
-- previously established postconditions. These paths are sufficient.
private theorem same_execution {a b : Version} (va : Verified a) (vb : Verified b)
    (incl : Includes a b) (proof : Ensures a output c goal) :
    Client.run a c = Client.run b c := by
  induction c generalizing goal with
  | done => rfl
  | ask q f ih =>
    obtain ⟨_, ready, rest⟩ := proof
    obtain ⟨_, same⟩ := ready.transfer va vb incl
    obtain ⟨answer, actual, valid, post⟩ := ready.total va
    simp only [Client.run, ← same, actual, Option.bind_eq_bind, Option.bind_some,
      ih answer (rest answer valid post)]

private theorem public_transfer (kept : PreservesExports ms entry ns other)
    (x : Checked ms entry text ds) (z : Checked ns other next es)
    (same : Client.run ⟨text, ds⟩ c = Client.run ⟨next, es⟩ c)
    (ran : runPublic ms entry c = some (events, y)) :
    runPublic ns other c = some (events, y) := by
  obtain ⟨old, visible⟩ := x.public_iff.mp ran
  exact z.public_iff.mpr ⟨same.symm.trans old, kept.history visible⟩

theorem PublicEquivalent.run_eq (h : PublicEquivalent ms entry ns other)
    (x : Checked ms entry text ds) (z : Checked ns other next es)
    (typed : Typed ⟨text, ds⟩ output c) : runPublic ms entry c = runPublic ns other c := by
  have eq := (x.equivalent_iff z).mp h.1
  have same := (eq.client (b := ⟨next, es⟩) x.canonical z.canonical typed).2
  apply Option.ext
  rintro ⟨vs, result⟩
  exact ⟨public_transfer h.2.1 x z same, public_transfer h.2.2 z x same.symm⟩

theorem PublicEquivalent.property (h : PublicEquivalent ms entry ns other)
    (x : Checked ms entry text ds) (z : Checked ns other next es)
    (proof : Ensures ⟨text, ds⟩ output c fun vs v => Public ms entry vs ∧ goal vs v) :
    ∃ vs v, runPublic ms entry c = some (vs, v) ∧ runPublic ns other c = some (vs, v) ∧
      Inputs [output] [v] ∧ Trace ⟨text, ds⟩ c vs v ∧ goal vs v := by
  have eq := (x.equivalent_iff z).mp h.1
  obtain ⟨va, vb, incl⟩ := eq.includes (a := ⟨text, ds⟩) (b := ⟨next, es⟩) x.canonical z.canonical
  have same := same_execution va vb incl proof
  obtain ⟨vs, v, ran, valid, trace, visible, holds⟩ := proof.with_trace.sound va
  have old := x.public_iff.mpr ⟨ran, visible⟩
  exact ⟨vs, v, old, public_transfer h.2.1 x z same old, valid, trace, holds⟩

theorem PublicRefines.reuse (h : PublicRefines ms entry ns other)
    (x : Checked ms entry text ds) (z : Checked ns other next es)
    (proof : Ensures ⟨text, ds⟩ output c fun vs v => Public ms entry vs ∧ goal vs v) :
    Ensures ⟨next, es⟩ output c fun vs v =>
      Public ns other vs ∧ Trace ⟨text, ds⟩ c vs v ∧ goal vs v := by
  have refines := (x.refines_iff z).mp h.1
  apply (refines.ensures (b := ⟨next, es⟩) x.canonical z.canonical proof.with_trace).weaken
  rintro vs v ⟨trace, visible, holds⟩
  exact ⟨h.2.history visible, trace, holds⟩

theorem PublicRefines.property (h : PublicRefines ms entry ns other)
    (x : Checked ms entry text ds) (z : Checked ns other next es)
    (proof : Ensures ⟨text, ds⟩ output c fun vs v => Public ms entry vs ∧ goal vs v) :
    ∃ vs v, runPublic ns other c = some (vs, v) ∧ Inputs [output] [v] ∧
      Trace ⟨text, ds⟩ c vs v ∧ goal vs v :=
  z.public_property (z.typed_iff.mp h.1.2.1) (h.reuse x z proof)

-- A refinement may add new exports. Only the successful old runs are
-- preserved, and equality of results needs a unique old specification.
theorem PublicRefines.preserve (h : PublicRefines ms entry ns other)
    (x : Checked ms entry text ds) (z : Checked ns other next es)
    (unique : UniquelySpecified text) (typed : Typed ⟨text, ds⟩ output c)
    (ran : runPublic ms entry c = some (events, y)) :
    runPublic ns other c = some (events, y) := by
  have refines := (x.refines_iff z).mp h.1
  have same := (refines.exact_client (b := ⟨next, es⟩) x.canonical z.canonical unique typed
    (history := events) (y := y)).1
  exact public_transfer h.2 x z same ran

theorem PublicRefines.exact (h : PublicRefines ms entry ns other)
    (x : Checked ms entry text ds) (z : Checked ns other next es)
    (unique : UniquelySpecified text)
    (proof : Ensures ⟨text, ds⟩ output c fun vs v => Public ms entry vs ∧ goal vs v) :
    ∃ vs v, runPublic ms entry c = some (vs, v) ∧ runPublic ns other c = some (vs, v) ∧
      Inputs [output] [v] ∧ Trace ⟨text, ds⟩ c vs v ∧ goal vs v := by
  obtain ⟨vs, v, ran, valid, trace, holds⟩ := h.property x z proof
  have visible := (proof.all_traces ⟨unique.1, x.canonical⟩ trace).2.1
  exact ⟨vs, v, x.public_iff.mpr ⟨trace.executed unique x.canonical, visible⟩,
    ran, valid, trace, holds⟩

end Versions

theorem TypedProgram.checked (ok : TypedProgram ms entry) :
    Checked ms entry (assemble ms) (declarations ms) := ok.1.1

theorem TypedProgram.verified (ok : TypedProgram ms entry) : Verified (version ms) :=
  ⟨ok.checked.typed_iff.mp ok, ok.checked.canonical⟩

def PublicRequest (ms : List Module) (entry : List Nat) (q : Request) (r : Kind) :=
  q.Ready (version ms) r ∧ exposed ms entry q = true

variable {r : Kind}

theorem TypedProgram.public_request (ok : TypedProgram ms entry) (old : PublicRequest ms entry q r) :
    ∃ v, Inputs [r] [v] ∧ q.Specifies (version ms) v ∧
      runPublic ms entry (.ask q .done) = some ([(q, v)], v) := by
  obtain ⟨v, actual, valid, post⟩ := old.1.total ok.verified
  refine ⟨v, valid, post, ok.checked.public_iff.mpr ⟨?_, ?_⟩⟩
  · change Client.run (version ms) (.ask q .done) = _
    simp only [Client.run, actual, Option.bind_eq_bind, Option.bind_some]
  · exact List.forall_mem_cons.mpr ⟨old.2, by simp⟩

-- For a removed callable export, a single request distinguishes the two
-- public interfaces. A pair always has at least one well-typed argument
-- list. The guard case can also use this theorem when its domain is inhabited.
theorem TypedProgram.lost_request (ok : TypedProgram ms entry) (old : PublicRequest ms entry q r)
    (lost : requestName q ∉ entryExports ns other) :
    ∃ v, Inputs [r] [v] ∧ q.Specifies (version ms) v ∧
      runPublic ms entry (.ask q .done) = some ([(q, v)], v) ∧
      runPublic ns other (.ask q .done) = none := by
  obtain ⟨v, valid, post, ran⟩ := ok.public_request old
  exact ⟨v, valid, post, ran, runPublic_hidden _ (Bool.eq_false_iff.mpr (mt exposed_iff.mp lost))⟩

theorem TypedProgram.lost_call (ok : TypedProgram ms entry) {i j : Nat}
    (old : Versions.Exported ms entry (.pair i j) n) (lost : n ∉ entryExports ns other) :
    ∃ xs r v, PublicRequest ms entry (.call n xs) r ∧ Inputs [r] [v] ∧
      runPublic ms entry (observeCall n xs) = some ([(.call n xs, v)], v) ∧
      runPublic ns other (observeCall n xs) = none := by
  obtain ⟨_, r, sig, ⟨xs, valid⟩, _⟩ := ok.2 i j old.1.1
  have ready : PublicRequest ms entry (.call n xs) r :=
    ⟨.call old.1 ((ok.checked.signature_eq i).symm.trans sig) valid, exposed_iff.mpr old.2⟩
  obtain ⟨v, hv, _, one, two⟩ := ok.lost_request ready (ns := ns) (other := other) lost
  exact ⟨xs, r, v, ready, hv, one, two⟩

namespace Versions

theorem PublicEquivalent.request (h : PublicEquivalent ms entry ns other)
    (old : PublicRequest ms entry q r) :
    PublicRequest ns other q r ∧ answer ms q = answer ns q := by
  have x := h.1.1.checked
  have z := h.1.2.1.checked
  obtain ⟨va, vb, incl⟩ := ((x.equivalent_iff z).mp h.1).includes
    (a := version ms) (b := version ns) x.canonical z.canonical
  obtain ⟨ready, same⟩ := old.1.transfer va vb incl
  exact ⟨⟨ready, h.2.1.requests old.2⟩, (x.answer_eq _).trans (same.trans (z.answer_eq _).symm)⟩

theorem PublicRefines.request (h : PublicRefines ms entry ns other)
    (old : PublicRequest ms entry q r) :
    PublicRequest ns other q r ∧
      ∀ v, Inputs [r] [v] → q.Specifies (version ns) v → q.Specifies (version ms) v := by
  have x := h.1.1.checked
  have z := h.1.2.1.checked
  obtain ⟨va, vb, ext⟩ := ((x.refines_iff z).mp h.1).extension
    (a := version ms) (b := version ns) x.canonical z.canonical
  obtain ⟨ready, same⟩ := old.1.retain va vb ext
  exact ⟨⟨ready, h.2.requests old.2⟩, same⟩

theorem PublicEquivalent.symm (h : PublicEquivalent ms entry ns other) :
    PublicEquivalent ns other ms entry :=
  ⟨⟨h.1.2.1, h.1.1, h.1.2.2.2, h.1.2.2.1⟩, h.2.2, h.2.1⟩

theorem PublicEquivalent.trans (h : PublicEquivalent ms entry ns other)
    (k : PublicEquivalent ns other ps last) : PublicEquivalent ms entry ps last := by
  have x := h.1.1.checked
  have z := h.1.2.1.checked
  have w := k.1.2.1.checked
  exact ⟨(x.equivalent_iff w).mpr (((x.equivalent_iff z).mp h.1).trans
    ((z.equivalent_iff w).mp k.1)), h.2.1.trans k.2.1, k.2.2.trans h.2.2⟩

theorem PublicRefines.trans (h : PublicRefines ms entry ns other)
    (k : PublicRefines ns other ps last) : PublicRefines ms entry ps last := by
  have x := h.1.1.checked
  have z := h.1.2.1.checked
  have w := k.1.2.1.checked
  exact ⟨(x.refines_iff w).mpr (((z.refines_iff w).mp k.1).trans
    ((x.refines_iff z).mp h.1)), h.2.trans k.2⟩

end Versions

end Source.Project
