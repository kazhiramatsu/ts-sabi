import EcmaClient
import EcmaPurity

/- A recursive callee may require arbitrarily many small steps as its
   arguments vary. Each call receives the same per-call budget. A client's
   eventual budget depends only on the path actually taken, even when
   continuations responding to other values would take much longer. -/
namespace ECMA.Recursion
open Primitive Source Source.Scalar Source.Comparison Coverage

def queryCompletion (p : Program) (file : Ident) (fuel : Nat) (q : Request) :
    Option Completion := do
  let f ← findProc p file (Project.requestName q)
  if f.exported then
    let args ← arguments q
    let .done result := run p fuel (start f args) | none
    some result
  else none

def reply (p : Program) (file : Ident) (kinds : Request → Option Kind)
    (fuel : Nat) (q : Request) : Option Datum := do
  let k ← kinds q
  let .ok v ← queryCompletion p file fuel q | none
  decodeResult k v

def runPublic (p : Program) (file : Ident) (kinds : Request → Option Kind) (fuel : Nat) :
    Client → Option (Client.History × Datum)
  | .done y => some ([], y)
  | .ask q f => do
    let x ← reply p file kinds fuel q
    let (events, y) ← runPublic p file kinds fuel (f x)
    some ((q, x) :: events, y)

variable {p : Program} {text js file : Ident} {ds : List Decl}
    {q : Request} {args : List Value} {x y : Datum} {k output : Kind}
    {kinds : Request → Option Kind} {c : Client} {events : Client.History}
    {fuel later : Nat} {step : Request × Datum} {answer : Completion}

theorem queryCompletion_iff :
    queryCompletion p file fuel q = some answer ↔
      ∃ f vs, findProc p file (Project.requestName q) = some f ∧ f.exported = true ∧
        arguments q = some vs ∧ run p fuel (start f vs) = .done answer := by
  constructor
  · intro hit
    obtain ⟨f, found, rest⟩ := Option.bind_eq_some_iff.mp hit
    split at rest
    · obtain ⟨vs, args, done⟩ := Option.bind_eq_some_iff.mp rest
      split at done <;> cases done
      exact ⟨f, vs, found, by assumption, args, by assumption⟩
    · contradiction
  · rintro ⟨f, vs, found, yes, input, hit⟩
    simp only [queryCompletion, found, yes, input, hit, Option.bind_eq_bind, Option.bind_some,
      ↓reduceIte]

theorem queryCompletion_eventually (input : arguments q = some args)
    (ran : Exports p file (Project.requestName q) args answer) :
    ∃ limit, ∀ fuel ≥ limit, queryCompletion p file fuel q = some answer := by
  obtain ⟨f, found, pub, red⟩ := ran
  obtain ⟨n, stable⟩ := red.eventually
  exact ⟨n, fun _ h => queryCompletion_iff.mpr ⟨f, args, found, pub, input, stable _ h⟩⟩

theorem queryCompletion_stable (hit : queryCompletion p file fuel q = some answer)
    (more : later ≥ fuel) : queryCompletion p file later q = some answer := by
  obtain ⟨f, vs, found, pub, args, done⟩ := queryCompletion_iff.mp hit
  have same := run_stable (p := p) (s := start f vs) (by simp [done]) more
  exact queryCompletion_iff.mpr ⟨f, vs, found, pub, args, same.trans done⟩

theorem reply_iff :
    reply p file kinds fuel q = some x ↔ ∃ tag v,
      kinds q = some tag ∧ queryCompletion p file fuel q = some (.ok v) ∧
        decodeResult tag v = some x := by
  constructor
  · intro hit
    obtain ⟨tag, kind, rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨out, ran, read⟩ := Option.bind_eq_some_iff.mp rest
    cases out with
    | error => contradiction
    | ok v => exact ⟨tag, v, kind, ran, read⟩
  · rintro ⟨tag, v, kind, ran, read⟩
    simp [reply, kind, ran, read]

theorem reply_stable (hit : reply p file kinds fuel q = some x)
    (more : later ≥ fuel) : reply p file kinds later q = some x := by
  obtain ⟨tag, v, kind, done, read⟩ := reply_iff.mp hit
  exact reply_iff.mpr ⟨tag, v, kind, queryCompletion_stable done more, read⟩

theorem reply_event (hit : reply p file kinds fuel q = some x) : Event p file q x := by
  obtain ⟨_, v, _, ran, read⟩ := reply_iff.mp hit
  obtain ⟨f, vs, found, pub, args, done⟩ := queryCompletion_iff.mp ran
  obtain ⟨mem, key, name⟩ := findProc_some found
  obtain ⟨i, idx⟩ := List.mem_iff_getElem?.mp mem
  have red := run_sound done
  exact ⟨i, vs, v, args, decode_value read, ⟨f, found, pub, red⟩, f, idx,
    by rwa [key, name], red⟩

theorem runPublic_reply (ran : runPublic p file kinds fuel c = some (events, y))
    (member : step ∈ events) : reply p file kinds fuel step.1 = some step.2 := by
  induction c generalizing events with
  | done => cases ran; cases member
  | ask request next ih =>
    rw [runPublic] at ran
    obtain ⟨_, hit, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_, _⟩, tail, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rcases List.mem_cons.mp member with rfl | inside
    · exact hit
    · exact ih _ tail inside

theorem runPublic_event (ran : runPublic p file kinds fuel c = some (events, y))
    (member : step ∈ events) : Event p file step.1 step.2 :=
  reply_event (runPublic_reply ran member)

theorem runPublic_visible (ran : runPublic p file kinds fuel c = some (events, y)) :
    Public p file events :=
  fun _ member => (runPublic_event ran member).visible

theorem hidden (denied : ¬ Visible p file q) (next : Datum → Client) :
    runPublic p file kinds fuel (.ask q next) = none := by
  rw [runPublic]
  cases hit : reply p file kinds fuel q with
  | none => rfl
  | some _ => exact (denied (reply_event hit).visible).elim

-- Stability of any successful run, regardless of typing or recursion.
theorem runPublic_stable (ran : runPublic p file kinds fuel c = some (events, y))
    (more : later ≥ fuel) : runPublic p file kinds later c = some (events, y) := by
  induction c generalizing events with
  | done => exact ran
  | ask request next ih =>
    rw [runPublic] at ran ⊢
    obtain ⟨x, hit, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨tail, out⟩, actual, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [reply_stable hit more, ih x actual, Option.bind_eq_bind, Option.bind_some]

-- Every logged call completes at the same budget in any external
-- environment. The returned state and the empty trace witness isolation.
theorem runPublic_pure (closed : Closed p) (scope : Scoped p) (iso : Purity.Isolated p)
    (ran : runPublic p file kinds fuel c = some (events, y)) (member : step ∈ events) :
    ∃ f vs v, findProc p file (Project.requestName step.1) = some f ∧ f.exported = true ∧
      arguments step.1 = some vs ∧ value step.2 = some v ∧
      ∀ more ≥ fuel, ∀ {σ : Type} (host : Purity.Host σ) (w : σ),
        Purity.execute p host more (start f vs) w = (.done (.ok v), w, []) := by
  obtain ⟨_, v, _, hit, read⟩ := reply_iff.mp (runPublic_reply ran member)
  obtain ⟨f, vs, found, pub, args, done⟩ := queryCompletion_iff.mp hit
  refine ⟨f, vs, v, found, pub, args, decode_value read, ?_⟩
  intro more enough σ host w
  rw [Purity.isolated closed scope iso (findProc_some found).1,
    run_stable (p := p) (s := start f vs) (by simp [done]) enough, done]

theorem reply_eventually (h : Matches p text ds) (correct : Source.TypedProgram text)
    (ready : q.Ready ⟨text, ds⟩ k) (visible : Visible p file q)
    (answer : q.answer ⟨text, ds⟩ = some x) (typed : Inputs [k] [x]) :
    ∃ limit, ∀ fuel ≥ limit, reply p file (resultKind ⟨text, ds⟩) fuel q = some x := by
  obtain ⟨_, w, input, value, ran⟩ := exported_answer h correct ready visible answer
  obtain ⟨limit, stable⟩ := queryCompletion_eventually input ran
  have readyKind := resultKind_ready (a := ⟨text, ds⟩) ⟨correct, h.source⟩ ready
  exact ⟨limit, fun n enough =>
    reply_iff.mpr ⟨k, w, readyKind, stable n enough, decode_typed typed value⟩⟩

private def exposed (p : Program) (file : Ident) (q : Request) : Bool :=
  p.any fun f => f.file == file && f.name == Project.requestName q && f.exported

private theorem exposed_iff :
    exposed p file q = true ↔ Visible p file q := by
  simp only [exposed, Visible, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc]

-- This comparison target applies the same public boundary to the source
-- answer function. The executing machine above never sees that function.
private theorem on_path (h : Matches p text ds) (correct : Source.TypedProgram text)
    (typed : Client.Typed ⟨text, ds⟩ output c) :
    ∃ limit, ∀ fuel ≥ limit,
      runPublic p file (resultKind ⟨text, ds⟩) fuel c =
        Project.runWith (exposed p file) (fun q => q.answer ⟨text, ds⟩) c := by
  induction typed with
  | done => exact ⟨0, fun _ _ => rfl⟩
  | @ask request tag next ready _ ih =>
    cases allowed : exposed p file request with
    | false =>
      have denied : ¬ Visible p file request := fun visible =>
        Bool.noConfusion (allowed.symm.trans (exposed_iff.mpr visible))
      exact ⟨0, fun _ _ => by rw [hidden denied, Project.runWith, allowed]; rfl⟩
    | true =>
      obtain ⟨z, answer, valid, _⟩ := ready.total ⟨correct, h.source⟩
      obtain ⟨first, head⟩ :=
        reply_eventually h correct ready (exposed_iff.mp allowed) answer valid
      obtain ⟨rest, tail⟩ := ih z valid
      refine ⟨max first rest, fun n enough => ?_⟩
      have firstDone := head n (Nat.le_trans (Nat.le_max_left _ _) enough)
      have restDone := tail n (Nat.le_trans (Nat.le_max_right _ _) enough)
      simp only [runPublic, Project.runWith, allowed, firstDone, answer, restDone,
        Option.bind_eq_bind, Option.bind_some]
      rfl

theorem public_iff (h : Matches p text ds) (correct : Source.TypedProgram text)
    (typed : Client.Typed ⟨text, ds⟩ output c) :
    ∃ limit, ∀ fuel ≥ limit, ∀ events y,
      runPublic p file (resultKind ⟨text, ds⟩) fuel c = some (events, y) ↔
        Client.run ⟨text, ds⟩ c = some (events, y) ∧ Public p file events := by
  obtain ⟨limit, stable⟩ := on_path (file := file) h correct typed
  refine ⟨limit, fun n enough history result => ?_⟩
  rw [stable n enough, Project.runWith_iff (v := ⟨text, ds⟩) (fun _ => rfl)]
  simp only [Public, exposed_iff]

-- No transient success is possible, including before the threshold.
theorem public_sound (h : Matches p text ds) (correct : Source.TypedProgram text)
    (typed : Client.Typed ⟨text, ds⟩ output c)
    (ran : runPublic p file (resultKind ⟨text, ds⟩) fuel c = some (events, y)) :
    Client.run ⟨text, ds⟩ c = some (events, y) ∧ Public p file events := by
  obtain ⟨limit, stable⟩ := public_iff (file := file) h correct typed
  exact (stable (max fuel limit) (Nat.le_max_right _ _) events y).mp
    (runPublic_stable ran (Nat.le_max_left _ _))

theorem public_possible (h : Matches p text ds) (correct : Source.TypedProgram text)
    (typed : Client.Typed ⟨text, ds⟩ output c) :
    (∃ fuel, runPublic p file (resultKind ⟨text, ds⟩) fuel c = some (events, y)) ↔
      Client.run ⟨text, ds⟩ c = some (events, y) ∧ Public p file events := by
  constructor
  · rintro ⟨_, ran⟩
    exact public_sound h correct typed ran
  · intro ran
    obtain ⟨limit, stable⟩ := public_iff (file := file) h correct typed
    exact ⟨limit, (stable _ (Nat.le_refl _) events y).mpr ran⟩

variable {ms outputs : List Project.Module}

theorem file_eq (h : Matches p text ds) (correct : Source.TypedProgram text)
    (parsed : read js = some p) (emission : JavaScript.Agrees text js ds)
    (typed : Client.Typed ⟨text, ds⟩ output c) :
    ∃ limit, ∀ fuel ≥ limit,
      runPublic p [] (resultKind ⟨text, ds⟩) fuel c = JavaScript.runPublic ⟨text, ds⟩ js c := by
  obtain ⟨limit, stable⟩ := public_iff (file := []) h correct typed
  refine ⟨limit, fun n enough => ?_⟩
  apply Option.ext
  rintro ⟨history, result⟩
  rw [stable n enough, emission.public_iff]
  simp only [Public, JavaScript.Public, file_visible parsed emission]

theorem project_eq (h : Matches p text ds) (correct : Source.TypedProgram text)
    (parsed : readProject outputs = some p) (emission : Project.Emission ms outputs)
    (checked : Project.Checked ms file text ds) (typed : Client.Typed ⟨text, ds⟩ output c) :
    ∃ limit, ∀ fuel ≥ limit,
      runPublic p file (resultKind ⟨text, ds⟩) fuel c = Project.runPublic ms file c := by
  obtain ⟨limit, stable⟩ := public_iff (file := file) h correct typed
  refine ⟨limit, fun n enough => ?_⟩
  apply Option.ext
  rintro ⟨history, result⟩
  rw [stable n enough, checked.public_iff]
  simp only [Public, Project.Public, project_visible parsed emission]

theorem clients (h : Matches p text ds) (correct : Source.TypedProgram text)
    (typed : Client.Typed ⟨text, ds⟩ output c)
    (allowed : ∀ vs x, Client.Trace ⟨text, ds⟩ c vs x → Public p file vs) :
    ∃ limit vs x, Inputs [output] [x] ∧ Client.Trace ⟨text, ds⟩ c vs x ∧
      (∀ fuel ≥ limit, runPublic p file (resultKind ⟨text, ds⟩) fuel c = some (vs, x)) ∧
      ∀ step ∈ vs, Event p file step.1 step.2 := by
  obtain ⟨vs, x, ran, valid, trace⟩ := typed.total ⟨correct, h.source⟩
  obtain ⟨limit, stable⟩ := public_iff (file := file) h correct typed
  have success := fun fuel enough => (stable fuel enough vs x).mpr ⟨ran, allowed _ _ trace⟩
  exact ⟨limit, vs, x, valid, trace, success,
    fun _ => runPublic_event (success limit (Nat.le_refl _))⟩

end ECMA.Recursion
