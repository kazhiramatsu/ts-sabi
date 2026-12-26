import EcmaSource
import EcmaRead
import EcmaTermination
import ProjectClientOutput
import ClientRules

/- An adaptive client of a JavaScript entry point. The caller provides
   the expected kind for decoding each reply. Neither that annotation nor
   any source implementation participates in choosing the JS value. -/
namespace ECMA
open Primitive Source Source.Scalar Source.Comparison Coverage

def arguments : Request → Option (List Value)
  | .call _ xs => xs.mapM value
  | .guard _ x => some [x]

def resultKind (v : Version) : Request → Option Kind
  | .call name _ => do
    let some (.pair i _) := Request.resolve v name | none
    let (_, k) ← signatureOf v.text v.ds i
    some k
  | .guard name _ => do
    let some (.guard _) := Request.resolve v name | none
    some .bool

-- A union and a singleton kind both erase to the same JS primitive.
def decodeResult : Kind → Value → Option Datum
  | .big, .big n => some (.big n)
  | .num, .num x => some (.num x)
  | .bool, .bool b => some (.bool b)
  | .str, .str s | .labels _, .str s => some (.str s)
  | .union _, v => some (.union v)
  | _, _ => none

def Visible (p : Program) (file : Ident) (q : Request) : Prop :=
  ∃ f ∈ p, f.file = file ∧ f.name = Project.requestName q ∧ f.exported = true

def Public (p : Program) (file : Ident) (events : Client.History) : Prop :=
  ∀ step ∈ events, Visible p file step.1

-- Keep an abrupt completion distinct from an unavailable call. A public
-- function can still call private helpers under ordinary lexical rules.
def queryCompletion (p : Program) (file : Ident) (q : Request) : Option Completion := do
  let f ← findProc p file (Project.requestName q)
  if f.exported then
    let vs ← arguments q
    let .done c := run p (cost p f) (start f vs) | none
    some c
  else none

def query (p : Program) (file : Ident) (q : Request) : Option Value := do
  let .ok x ← queryCompletion p file q | none
  some x

def reply (p : Program) (file : Ident) (kinds : Request → Option Kind)
    (q : Request) : Option Datum := do
  let k ← kinds q
  let v ← query p file q
  decodeResult k v

def runPublic (p : Program) (file : Ident) (kinds : Request → Option Kind) :
    Client → Option (Client.History × Datum)
  | .done y => some ([], y)
  | .ask q f => do
    let x ← reply p file kinds q
    let (vs, y) ← runPublic p file kinds (f x)
    some ((q, x) :: vs, y)

-- Every logged response carries both a public invocation and the precise
-- procedure index at which the small-step judgement was established.
def Event (p : Program) (file : Ident) (q : Request) (x : Datum) : Prop :=
  ∃ i vs v, arguments q = some vs ∧ value x = some v ∧
    Exports p file (Project.requestName q) vs (.ok v) ∧ Applies p i vs (.ok v)

variable {p : Program} {text js file : Ident} {ds : List Decl}
    {q : Request} {vs : List Value} {v : Value} {x y : Datum} {k output : Kind}
    {kinds : Request → Option Kind} {c : Client} {events : Client.History}

theorem decode_value (h : decodeResult k v = some x) : value x = some v := by
  cases k <;> cases v <;> cases h <;> rfl

theorem decode_typed (hx : Inputs [k] [x]) (hv : value x = some v) :
    decodeResult k v = some x := by
  cases hx <;> cases hv <;> rfl

theorem queryCompletion_sound {out : Completion} (hit : queryCompletion p file q = some out) :
    ∃ args, arguments q = some args ∧ Exports p file (Project.requestName q) args out := by
  obtain ⟨f, found, hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit
  · obtain ⟨xs, hv, hit⟩ := Option.bind_eq_some_iff.mp hit
    split at hit <;> cases hit
    exact ⟨xs, hv, f, found, by assumption, run_sound (by assumption)⟩
  · cases hit

theorem queryCompletion_complete {out : Completion} (bound : Bounded p) (args : arguments q = some vs)
    (executed : Exports p file (Project.requestName q) vs out) :
    queryCompletion p file q = some out := by
  obtain ⟨f, found, exported, red⟩ := executed
  have ok := (bound.run_iff (findProc_some found).1 vs).mpr red
  simp only [queryCompletion, found, exported, args, ok, Option.bind_eq_bind, Option.bind_some,
    ↓reduceIte]

theorem queryCompletion_iff {out : Completion} (bound : Bounded p) :
    queryCompletion p file q = some out ↔
      ∃ args, arguments q = some args ∧ Exports p file (Project.requestName q) args out :=
  ⟨queryCompletion_sound, fun ⟨_, args, ran⟩ => queryCompletion_complete bound args ran⟩

theorem query_ok : query p file q = some v ↔ queryCompletion p file q = some (.ok v) := by
  unfold query
  cases queryCompletion p file q with
  | none => simp
  | some out => cases out <;> simp

theorem query_sound (hit : query p file q = some v) :
    ∃ args, arguments q = some args ∧ Exports p file (Project.requestName q) args (.ok v) :=
  queryCompletion_sound (query_ok.mp hit)

theorem query_complete (bound : Bounded p) (args : arguments q = some vs)
    (executed : Exports p file (Project.requestName q) vs (.ok v)) :
    query p file q = some v :=
  query_ok.mpr (queryCompletion_complete bound args executed)

theorem query_iff (bound : Bounded p) :
    query p file q = some v ↔
      ∃ args, arguments q = some args ∧ Exports p file (Project.requestName q) args (.ok v) :=
  ⟨query_sound, fun ⟨_, args, ran⟩ => query_complete bound args ran⟩

theorem Mirrors.query_failure {i : Nat} {f : Proc} {fault : Fault} {xs : List Datum}
    (h : Mirrors p text ds i xs) (bound : Bounded p) (found : p[i]? = some f)
    (offered : f.exported = true)
    (failed : Source.Scalar.invoke text ds i xs = some (.error fault)) :
    RangeFault fault ∧
    queryCompletion p f.file (.call f.name xs) = some (.error .rangeError) ∧
    query p f.file (.call f.name xs) = none := by
  obtain ⟨cause, args, values, ran⟩ := h.failure failed
  have thrown : queryCompletion p f.file (.call f.name xs) = some (.error .rangeError) :=
    queryCompletion_complete bound values (ran.exported found offered)
  exact ⟨cause, thrown, by simp [query, thrown]⟩

theorem reply_event (hit : reply p file kinds q = some x) : Event p file q x := by
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v, got, decode⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨xs, readArgs, f, found, yes, red⟩ := query_sound got
  obtain ⟨mem, key, name⟩ := findProc_some found
  obtain ⟨i, idx⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨i, xs, v, readArgs, decode_value decode, ⟨_, found, yes, red⟩,
    f, idx, by rwa [key, name], red⟩

theorem Event.visible (h : Event p file q x) : Visible p file q := by
  obtain ⟨_, _, _, _, _, ⟨f, found, yes, _⟩, _⟩ := h
  obtain ⟨mem, key, name⟩ := findProc_some found
  exact ⟨f, mem, key, name, yes⟩

theorem runPublic_event (ran : runPublic p file kinds c = some (events, y))
    {step : Request × Datum} (member : step ∈ events) : Event p file step.1 step.2 := by
  induction c generalizing events with
  | done => cases ran; cases member
  | ask request f ih =>
    rw [runPublic] at ran
    obtain ⟨_, hit, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_, _⟩, tail, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rcases List.mem_cons.mp member with rfl | later
    · exact reply_event hit
    · exact ih _ tail later

theorem runPublic_visible (ran : runPublic p file kinds c = some (events, y)) :
    Public p file events :=
  fun _ member => (runPublic_event ran member).visible

theorem hidden (denied : ¬ Visible p file q) (f : Datum → Client) :
    runPublic p file kinds (.ask q f) = none := by
  cases h : runPublic p file kinds (.ask q f) with
  | none => rfl
  | some res =>
    rw [runPublic] at h
    obtain ⟨_, hit, _⟩ := Option.bind_eq_some_iff.mp h
    exact (denied (reply_event hit).visible).elim

variable {i : Nat} {t : Task} {a : Version}

theorem resultKind_ready (ok : Verified a) (ready : q.Ready a k) :
    resultKind a q = some k := by
  cases ready with
  | call named sig _ => simp only [resultKind, Request.resolved ok named, sig, Option.bind_eq_bind, Option.bind_some]
  | guard named _ _ _ => simp only [resultKind, Request.resolved ok named]

private theorem name_unique {f g : Proc} (names : Names p ds) (fresh : (ds.map Decl.name).Nodup)
    (hf : f ∈ p) (hg : g ∈ p) (eq : f.name = g.name) : f = g := by
  have order : ds.map Decl.name = p.map Proc.name := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) names.2
  rw [order] at fresh
  obtain ⟨i, fi⟩ := List.mem_iff_getElem?.mp hf
  obtain ⟨j, gj⟩ := List.mem_iff_getElem?.mp hg
  have limit : i < (p.map Proc.name).length := by
    rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp fi).1
  have same : (p.map Proc.name)[i]? = (p.map Proc.name)[j]? := by
    simp only [List.getElem?_map, fi, gj, Option.map_some, eq]
  obtain rfl := (fresh.getElem?_inj limit).mp same
  exact Option.some.inj (fi.symm.trans gj)

private theorem public_call (ok : Verified a) (names : Names p a.ds)
    (named : Named a t (Project.requestName q)) (visible : Visible p file q)
    {r : Completion} (applied : Applies p (entry t) vs r) :
    Exports p file (Project.requestName q) vs r := by
  obtain ⟨g, hg, key, label, offered⟩ := visible
  obtain ⟨f, position, found, red⟩ := applied
  obtain ⟨d, hd, id, name, _⟩ := names.identify position
  obtain ⟨_, e, he, index, title⟩ := named
  obtain rfl := Source.same_declaration ok.covered.2.1 (List.mem_of_getElem? hd) he (id.trans index.symm)
  obtain rfl := name_unique names ok.covered.2.2.1 (List.mem_of_getElem? position) hg
    (name.symm.trans (title.trans label.symm))
  exact ⟨_, by rwa [← key, ← label], offered, red⟩

-- For a typed request the contract establishes a source result. Independently
-- executing the matching JS procedure yields the same value after erasure.
private theorem exported_answer (h : Matches p text ds) (correct : Source.TypedProgram text)
    (ready : q.Ready ⟨text, ds⟩ k) (visible : Visible p file q)
    (answer : q.answer ⟨text, ds⟩ = some x) :
    ∃ args w, arguments q = some args ∧ value x = some w ∧
      Exports p file (Project.requestName q) args (.ok w) := by
  have ok : Verified ⟨text, ds⟩ := ⟨correct, h.source⟩
  cases ready with
  | @call n i j ps kind xs named sig valid =>
    rw [Request.call_answer ok named] at answer
    obtain ⟨result, run, hit⟩ := Option.bind_eq_some_iff.mp answer
    cases result with
    | error => cases hit
    | ok y =>
      cases hit
      obtain ⟨args, w, input, returned, applied⟩ :=
        ((h.pair named.1).1.inputs sig valid).success run
      exact ⟨args, w, input, returned, public_call (t := .pair i j) (q := .call n xs) ok h.names named visible applied⟩
  | @guard n i pred x named parsed valid allowed =>
    rw [Request.guard_answer ok named parsed] at answer
    cases answer
    obtain ⟨pred', hit, evaluate⟩ := h.guard named.1
    cases parsed.symm.trans hit
    exact ⟨[x], _, rfl, rfl, public_call (t := .guard i) (q := .guard n x) ok h.names named visible (evaluate x valid allowed)⟩

theorem Matches.reply_iff (h : Matches p text ds) (correct : Source.TypedProgram text)
    (bound : Bounded p) (ready : q.Ready ⟨text, ds⟩ k) :
    reply p file (resultKind ⟨text, ds⟩) q = some x ↔
      q.answer ⟨text, ds⟩ = some x ∧ Visible p file q := by
  have ok : Verified ⟨text, ds⟩ := ⟨correct, h.source⟩
  obtain ⟨y, out, typed, _⟩ := ready.total ok
  have publicReply (visible : Visible p file q) :
      reply p file (resultKind ⟨text, ds⟩) q = some y := by
    obtain ⟨args, w, input, returned, exposed⟩ := exported_answer h correct ready visible out
    simp only [reply, resultKind_ready ok ready, query_complete bound input exposed,
      Option.bind_eq_bind, Option.bind_some, decode_typed typed returned]
  rw [out, Option.some.injEq]
  refine ⟨fun run => ?_, ?_⟩
  · have seen := (reply_event run).visible
    exact ⟨Option.some.inj ((publicReply seen).symm.trans run), seen⟩
  · rintro ⟨rfl, yes⟩; exact publicReply yes

theorem Matches.public_iff (h : Matches p text ds) (correct : Source.TypedProgram text)
    (bound : Bounded p) (typed : Client.Typed ⟨text, ds⟩ output c) :
    runPublic p file (resultKind ⟨text, ds⟩) c = some (events, y) ↔
      Client.run ⟨text, ds⟩ c = some (events, y) ∧ Public p file events := by
  have ok : Verified ⟨text, ds⟩ := ⟨correct, h.source⟩
  induction typed generalizing events with
  | done =>
    simp only [runPublic, Client.run]
    exact ⟨fun eq => ⟨eq, by cases eq; simp [Public]⟩, And.left⟩
  | @ask request kind next ready _ ih =>
    obtain ⟨x, ans, valid, _⟩ := ready.total ok
    rw [runPublic, Client.run, ans]
    simp only [Option.bind_eq_bind, Option.bind_some]
    constructor
    · intro ran
      obtain ⟨z, hit, tail⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨result, seen⟩ := (h.reply_iff correct bound ready).mp hit
      obtain rfl := Option.some.inj (ans.symm.trans result)
      obtain ⟨⟨_, _⟩, rest, eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      obtain ⟨actual, visible⟩ := (ih _ valid).mp rest
      exact ⟨by simp only [actual, Option.bind_some], List.forall_mem_cons.mpr ⟨seen, visible⟩⟩
    · rintro ⟨ran, visible⟩
      obtain ⟨⟨_, _⟩, rest, eq⟩ := Option.bind_eq_some_iff.mp ran
      cases eq
      obtain ⟨opened, allowed⟩ := List.forall_mem_cons.mp visible
      have first := (h.reply_iff correct bound ready).mpr ⟨ans, opened⟩
      have actual := (ih _ valid).mpr ⟨rest, allowed⟩
      simp only [first, actual, Option.bind_some]

theorem Matches.public_exact (h : Matches p text ds) (unique : UniquelySpecified text)
    (bound : Bounded p) (typed : Client.Typed ⟨text, ds⟩ output c) :
    runPublic p file (resultKind ⟨text, ds⟩) c = some (events, y) ↔
      Client.Trace ⟨text, ds⟩ c events y ∧ Public p file events := by
  rw [h.public_iff unique.1 bound typed, typed.exact unique h.source]

theorem Matches.public_property (h : Matches p text ds) (correct : Source.TypedProgram text)
    (bound : Bounded p) {goal : Client.Property}
    (proof : Client.Ensures ⟨text, ds⟩ output c (fun vs v => Public p file vs ∧ goal vs v)) :
    ∃ vs v, runPublic p file (resultKind ⟨text, ds⟩) c = some (vs, v) ∧
      Inputs [output] [v] ∧ goal vs v := by
  induction c generalizing goal with
  | done v =>
    obtain ⟨valid, _, claim⟩ := proof
    exact ⟨_, _, rfl, valid, claim⟩
  | ask r f ih =>
    obtain ⟨_, ready, post⟩ := proof
    obtain ⟨x, ans, valid, spec⟩ := ready.total ⟨correct, h.source⟩
    have state := post x valid spec
    obtain ⟨_, _, _, _, openAll, _⟩ := state.sound ⟨correct, h.source⟩
    have visible := (List.forall_mem_cons.mp openAll).1
    have first := (h.reply_iff correct bound ready).mpr ⟨ans, visible⟩
    obtain ⟨_, _, tail, returned, claim⟩ :=
      ih x (goal := fun ws y => goal ((r, x) :: ws) y)
        (state.weaken (fun _ _ info => ⟨(List.forall_mem_cons.mp info.1).2, info.2⟩))
    exact ⟨_, _, by simp only [runPublic, first, Option.bind_eq_bind, Option.bind_some, tail],
      returned, claim⟩

variable {ms outputs : List Project.Module}

private def visibleId (file n : Ident) (id : Ident × Imports × Bool × Ident × List Ident) : Prop :=
  id.1 = file ∧ id.2.2.2.1 = n ∧ id.2.2.1 = true

private theorem mapped {α β : Type} (xs : List α) (f : α → β) (P : β → Prop) :
    (∃ y ∈ xs.map f, P y) ↔ ∃ x ∈ xs, P (f x) := by
  constructor
  · rintro ⟨y, member, valid⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    exact ⟨x, hx, valid⟩
  · rintro ⟨x, hx, valid⟩
    exact ⟨_, List.mem_map_of_mem hx, valid⟩

private theorem visible_iff :
    Visible p file q ↔ ∃ id ∈ p.map Proc.identity, visibleId file (Project.requestName q) id := by
  rw [mapped]
  rfl

private theorem ids_iff (home : Ident) (imports : Imports) :
    (∃ id ∈ identities home imports js, visibleId file (Project.requestName q) id) ↔
      home = file ∧ Project.requestName q ∈ JavaScript.exportNames js := by
  rw [identities, mapped, JavaScript.exported_iff]
  by_cases same : home = file
  · subst home
    cases surface : JavaScript.definitions js <;>
      simp [visibleId, JavaScript.bindings, surface, and_comm, and_left_comm]
  · simp [visibleId, same]

theorem project_visible (parsed : readProject outputs = some p) (emitted : Project.Emission ms outputs) :
    Visible p file q ↔ Project.exposed ms file q = true := by
  rw [visible_iff, readProject_identities parsed, ← emitted.exposed_eq,
    Project.exposedEmitted, Project.exposedBy_iff]
  constructor
  · rintro ⟨id, member, yes⟩
    obtain ⟨m, hm, hid⟩ := List.mem_flatMap.mp member
    exact ⟨m, hm, (ids_iff _ _).mp ⟨_, hid, yes⟩⟩
  · rintro ⟨m, hm, yes⟩
    obtain ⟨id, hid, head⟩ := (ids_iff m.name (Reader.imports m)).mpr yes
    exact ⟨id, List.mem_flatMap.mpr ⟨m, hm, hid⟩, head⟩

theorem file_visible (parsed : read js = some p) (emitted : JavaScript.Agrees text js ds) :
    Visible p [] q ↔ JavaScript.exposed (JavaScript.expectedBindings text) q = true := by
  rw [visible_iff, read_identities parsed, ids_iff, and_iff_right rfl,
    JavaScript.exported_iff, ← emitted.surface]
  cases q <;> rfl

theorem Matches.project_iff (h : Matches p text ds) (correct : Source.TypedProgram text)
    (bound : Bounded p) (parsed : readProject outputs = some p)
    (emission : Project.Emission ms outputs) (checked : Project.Checked ms file text ds)
    (typed : Client.Typed ⟨text, ds⟩ output c) :
    runPublic p file (resultKind ⟨text, ds⟩) c = some (events, y) ↔
      Project.runPublic ms file c = some (events, y) := by
  rw [h.public_iff correct bound typed, checked.public_iff]
  simp only [Public, Project.Public, project_visible parsed emission]

theorem Matches.file_iff (h : Matches p text ds) (correct : Source.TypedProgram text)
    (bound : Bounded p) (parsed : read js = some p) (emission : JavaScript.Agrees text js ds)
    (typed : Client.Typed ⟨text, ds⟩ output c) :
    runPublic p [] (resultKind ⟨text, ds⟩) c = some (events, y) ↔
      JavaScript.runPublic ⟨text, ds⟩ js c = some (events, y) := by
  rw [h.public_iff correct bound typed, emission.public_iff]
  simp only [Public, JavaScript.Public, file_visible parsed emission]

-- Both directions hold even when the client eventually asks for a private
-- helper. In that case both sides reject the request and return none.
private theorem same_result {α : Type} {u v : Option (Client.History × α)}
    (same : ∀ {xs x}, u = some (xs, x) ↔ v = some (xs, x)) : u = v := by
  cases u with
  | some pair => obtain ⟨xs, x⟩ := pair; exact (same.mp rfl).symm
  | none =>
    cases v with
    | none => rfl
    | some pair => obtain ⟨xs, x⟩ := pair; exact same.mpr rfl

theorem Matches.project_eq (h : Matches p text ds) (correct : Source.TypedProgram text)
    (bound : Bounded p) (parsed : readProject outputs = some p)
    (emission : Project.Emission ms outputs) (checked : Project.Checked ms file text ds)
    (typed : Client.Typed ⟨text, ds⟩ output c) :
    runPublic p file (resultKind ⟨text, ds⟩) c = Project.runPublic ms file c :=
  same_result (h.project_iff correct bound parsed emission checked typed)

theorem Matches.file_eq (h : Matches p text ds) (correct : Source.TypedProgram text)
    (bound : Bounded p) (parsed : read js = some p) (emission : JavaScript.Agrees text js ds)
    (typed : Client.Typed ⟨text, ds⟩ output c) :
    runPublic p [] (resultKind ⟨text, ds⟩) c = JavaScript.runPublic ⟨text, ds⟩ js c :=
  same_result (h.file_iff correct bound parsed emission typed)

theorem Matches.clients (h : Matches p text ds) (correct : Source.TypedProgram text)
    (bound : Bounded p) (typed : Client.Typed ⟨text, ds⟩ output c)
    (allowed : ∀ vs x, Client.Trace ⟨text, ds⟩ c vs x → Public p file vs) :
    ∃ vs x, runPublic p file (resultKind ⟨text, ds⟩) c = some (vs, x) ∧
      Inputs [output] [x] ∧ Client.Trace ⟨text, ds⟩ c vs x ∧
      ∀ step ∈ vs, Event p file step.1 step.2 := by
  obtain ⟨vs, x, history, valid, trace⟩ := typed.total ⟨correct, h.source⟩
  have run := (h.public_iff correct bound typed).mpr ⟨history, allowed _ _ trace⟩
  exact ⟨vs, x, run, valid, trace, fun _ => runPublic_event run⟩
end ECMA
