import ProjectProgram
import JavaScriptClient

/- Calling into a project starts at the entry module. A dependency may
   export a name to its importers without exposing it to an external
   client. Check each request before evaluating its implementation. -/
namespace Source.Project
open Primitive Scalar Comparison Coverage

def requestName : Request → List Nat
  | .call n _ | .guard n _ => n

def exposedBy (exports : Module → List (List Nat)) (ms : List Module)
    (entry : List Nat) (q : Request) : Bool :=
  ms.any fun m => m.name == entry && (exports m).contains (requestName q)

def exposed (ms : List Module) (entry : List Nat) : Request → Bool :=
  exposedBy Module.exports ms entry

def Public (ms : List Module) (entry : List Nat) (events : Client.History) : Prop :=
  ∀ step ∈ events, exposed ms entry step.1 = true

-- Parameterize execution by the function and guard readers. A second
-- interpreter can supply bodies parsed from the emitted modules.
def answerWith (ms : List Module) (call : Nat → List Datum → Option (Except Fault Datum))
    (test : Nat → Option Predicate) : Request → Option Datum
  | .call n args => do
    let some (.pair i _) := Request.resolve ⟨assemble ms, declarations ms⟩ n | none
    let .ok x ← call i args | none
    some x
  | .guard n value => do
    let some (.guard i) := Request.resolve ⟨assemble ms, declarations ms⟩ n | none
    let p ← test i
    (callGuard p value).run.map Datum.bool

def answer (ms : List Module) : Request → Option Datum :=
  answerWith ms (invoke ms) (predicateAt ms)

def runWith (allowed : Request → Bool) (reply : Request → Option Datum) :
    Client → Option (Client.History × Datum)
  | .done y => some ([], y)
  | .ask q f => do
    guard (allowed q)
    let x ← reply q
    let (rest, y) ← runWith allowed reply (f x)
    some ((q, x) :: rest, y)

def runPublic (ms : List Module) (entry : List Nat) : Client → Option (Client.History × Datum) :=
  runWith (exposed ms entry) (answer ms)

variable {ms : List Module} {entry text : List Nat} {ds : List Decl}
    {m d : Module} {q : Request} {c : Client} {output : Kind}
    {events : Client.History} {y : Datum} {goal : Client.Property} {v : Version}

theorem exposedBy_iff (exports : Module → List (List Nat)) :
    exposedBy exports ms entry q = true ↔
      ∃ m ∈ ms, m.name = entry ∧ requestName q ∈ exports m := by
  simp only [exposedBy, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]

theorem Linked.exposed_iff (h : Linked ms entry) (hm : m ∈ ms) (main : m.name = entry) :
    exposed ms entry q = true ↔ requestName q ∈ m.exports := by
  rw [exposed, exposedBy_iff]
  constructor
  · rintro ⟨d, hd, key, found⟩
    exact h.unique hd hm (key.trans main.symm) ▸ found
  · exact fun found => ⟨m, hm, main, found⟩

-- Importing a name does not re-export it. This follows already from
-- local disjointness of declarations and imports in the entry module.
theorem Linked.import_hidden (h : Linked ms entry) (hm : m ∈ ms) (main : m.name = entry)
    (imported : requestName q ∈ m.importNames) : exposed ms entry q = false := by
  apply Bool.eq_false_iff.mpr
  intro opened
  have localName := Module.export_header ((h.exposed_iff hm main).mp opened)
  exact (List.nodup_append.mp (List.nodup_append.mp (h.valid hm).local_distinct).1).2.2
    _ imported _ localName rfl

private theorem owner_unique {n : List Nat} (fresh : (names ms).Nodup)
    (hm : m ∈ ms) (hd : d ∈ ms) (one : n ∈ m.headers.map Header.name)
    (two : n ∈ d.headers.map Header.name) : m = d := by
  induction ms with
  | nil => cases hm
  | cons a ms ih =>
    rw [names, List.flatMap_cons, List.nodup_append] at fresh
    rcases List.mem_cons.mp hm with rfl | hm' <;> rcases List.mem_cons.mp hd with rfl | hd'
    · rfl
    · exact (fresh.2.2 _ (List.mem_append_left _ one) _
        (List.mem_flatMap.mpr ⟨_, hd', List.mem_append_left _ two⟩) rfl).elim
    · exact (fresh.2.2 _ (List.mem_append_left _ two) _
        (List.mem_flatMap.mpr ⟨_, hm', List.mem_append_left _ one⟩) rfl).elim
    · exact ih fresh.2.1 hm' hd'

-- Even transitive dependencies are inaccessible through the entry
-- interface, including functions that they export in their own right.
theorem Checked.dependency_hidden (h : Checked ms entry text ds)
    (hd : d ∈ ms) (other : d.name ≠ entry) (declared : requestName q ∈ d.headers.map Header.name) :
    exposed ms entry q = false := by
  apply Bool.eq_false_iff.mpr
  intro opened
  obtain ⟨m, hm, key, found⟩ := (exposedBy_iff Module.exports).mp opened
  have eq := owner_unique (List.nodup_append.mp h.fresh).1 hd hm declared
    (Module.export_header found)
  exact other (eq ▸ key)

theorem runPublic_hidden (f : Datum → Client) (hidden : exposed ms entry q = false) :
    runPublic ms entry (.ask q f) = none := by
  simp [runPublic, runWith, hidden, guard]

theorem Checked.answer_eq (h : Checked ms entry text ds) (r : Request) :
    answer ms r = r.answer ⟨text, ds⟩ := by
  cases r with
  | call n args =>
    simp only [answer, answerWith, Request.answer, h.formed, h.locations, h.invoke_eq] <;> rfl
  | guard n value =>
    simp only [answer, answerWith, Request.answer, h.formed, h.locations]
    cases found : Request.resolve ⟨text, ds⟩ n with
    | none => rfl
    | some t =>
      cases t with
      | pair => rfl
      | guard i =>
        have mem : Task.guard i ∈ tasks ds := List.mem_of_find?_eq_some found
        simp only [h.predicate_eq mem]

theorem runWith_iff {allowed : Request → Bool} {reply : Request → Option Datum}
    (same : ∀ r, reply r = r.answer v) :
    runWith allowed reply c = some (events, y) ↔
      Client.run v c = some (events, y) ∧ ∀ e ∈ events, allowed e.1 = true := by
  induction c generalizing events with
  | done =>
    simp only [runWith, Client.run]
    exact ⟨fun eq => ⟨eq, by cases eq; simp⟩, And.left⟩
  | ask r f ih =>
    rw [runWith, Client.run, same]
    cases seen : r.answer v with
    | none => simp [guard]
    | some x =>
      constructor
      · intro h
        obtain ⟨_, available, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.bind_eq_bind, Option.bind_some] at h
        obtain ⟨⟨tail, z⟩, ran, eq⟩ := Option.bind_eq_some_iff.mp h
        cases eq
        obtain ⟨execution, safe⟩ := (ih x).mp ran
        have ok : allowed r = true := by
          cases visible : allowed r with
          | false => simp [guard, visible] at available
          | true => rfl
        exact ⟨by simp only [Option.bind_eq_bind, Option.bind_some, execution],
          List.forall_mem_cons.mpr ⟨ok, safe⟩⟩
      · rintro ⟨h, all⟩
        simp only [Option.bind_eq_bind, Option.bind_some] at h
        obtain ⟨⟨tail, z⟩, ran, eq⟩ := Option.bind_eq_some_iff.mp h
        cases eq
        obtain ⟨ok, safe⟩ := List.forall_mem_cons.mp all
        have next := (ih x).mpr ⟨ran, safe⟩
        simp only [ok, guard, Option.bind_eq_bind, Option.bind_some, next] <;> rfl

theorem Checked.public_iff (h : Checked ms entry text ds) :
    runPublic ms entry c = some (events, y) ↔
      Client.run ⟨text, ds⟩ c = some (events, y) ∧ Public ms entry events :=
  runWith_iff h.answer_eq

theorem Checked.public_exact (h : Checked ms entry text ds) (unique : UniquelySpecified text)
    (typed : Client.Typed ⟨text, ds⟩ output c) :
    runPublic ms entry c = some (events, y) ↔
      Client.Trace ⟨text, ds⟩ c events y ∧ Public ms entry events := by
  rw [h.public_iff, typed.exact unique h.canonical]

theorem Checked.typed_iff (h : Checked ms entry text ds) :
    TypedProgram ms entry ↔ Source.TypedProgram text := by
  refine ⟨?_, h.typed⟩
  intro typed
  refine Source.typed_program (h.correct_iff.mp typed.1) h.canonical (result_laws_iff.mpr ?_)
  intro t mem
  cases t with
  | guard => trivial
  | pair i j =>
    obtain ⟨_, _, sig, _, total⟩ := typed.2 i j (h.locations.symm ▸ mem)
    rw [h.signature_eq] at sig
    intro ps k signature args valid v ran
    rw [signature] at sig
    cases sig
    obtain ⟨_, hv, _, only⟩ := total args valid
    exact only v ((h.invoke_eq _ _).trans ran) ▸ hv

theorem Checked.public_property (h : Checked ms entry text ds) (correct : Source.TypedProgram text)
    (proof : Client.Ensures ⟨text, ds⟩ output c fun vs x => Public ms entry vs ∧ goal vs x) :
    ∃ vs x, runPublic ms entry c = some (vs, x) ∧ Inputs [output] [x] ∧ goal vs x := by
  obtain ⟨vs, x, ran, valid, visible, claim⟩ := proof.sound ⟨correct, h.canonical⟩
  exact ⟨vs, x, h.public_iff.mpr ⟨ran, visible⟩, valid, claim⟩

theorem Checked.public_property_iff (h : Checked ms entry text ds) (unique : UniquelySpecified text)
    (typed : Client.Typed ⟨text, ds⟩ output c) :
    (Client.Ensures ⟨text, ds⟩ output c fun vs x => Public ms entry vs ∧ goal vs x) ↔
      ∃ vs x, runPublic ms entry c = some (vs, x) ∧ goal vs x := by
  simp only [typed.ensures_exact unique h.canonical, h.public_iff, and_assoc]

-- Typing alone allows calls to internal declarations. In a verified
-- project the only additional cause of failure at the public boundary
-- is a request whose name is absent from the entry module's exports.
theorem Checked.public_outcome (h : Checked ms entry text ds) (correct : TypedProgram ms entry)
    (typed : Client.Typed ⟨text, ds⟩ output c) :
    ∃ vs x, Client.run ⟨text, ds⟩ c = some (vs, x) ∧ Inputs [output] [x] ∧
      Client.Trace ⟨text, ds⟩ c vs x ∧ Client.Native vs x ∧
      (runPublic ms entry c = some (vs, x) ↔ Public ms entry vs) ∧
      (runPublic ms entry c = none ↔ ∃ step ∈ vs, exposed ms entry step.1 = false) := by
  obtain ⟨vs, x, ran, valid, trace⟩ := typed.total ⟨h.typed_iff.mp correct, h.canonical⟩
  refine ⟨vs, x, ran, valid, trace, ⟨valid.native x (by simp), trace.requests⟩,
    h.public_iff.trans (and_iff_right ran), ?_⟩
  constructor
  · intro bad
    have notPublic : ¬ Public ms entry vs := fun visible => by
      have ok := h.public_iff.mpr ⟨ran, visible⟩
      rw [bad] at ok
      contradiction
    simpa [Public] using notPublic
  · rintro ⟨step, member, absent⟩
    cases publicRun : runPublic ms entry c with
    | none => rfl
    | some p =>
      obtain ⟨ws, z⟩ := p
      obtain ⟨actual, visible⟩ := h.public_iff.mp publicRun
      cases Option.some.inj (actual.symm.trans ran)
      exact (Bool.false_ne_true (absent.symm.trans (visible _ member))).elim

theorem Checked.public_clients (h : Checked ms entry text ds) (correct : TypedProgram ms entry)
    (typed : Client.Typed ⟨text, ds⟩ output c)
    (permitted : ∀ vs x, Client.Trace ⟨text, ds⟩ c vs x → Public ms entry vs) :
    ∃ vs x, runPublic ms entry c = some (vs, x) ∧ Inputs [output] [x] ∧
      Client.Trace ⟨text, ds⟩ c vs x ∧ Client.Native vs x := by
  obtain ⟨vs, x, _, valid, trace, native, success, _⟩ := h.public_outcome correct typed
  exact ⟨vs, x, success.mpr (permitted vs x trace), valid, trace, native⟩

end Source.Project
