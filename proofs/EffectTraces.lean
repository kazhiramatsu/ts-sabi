import EffectContract
import EffectRead
import EffectProgram
import EffectUpdate

/- Callers can depend on every completion, including RangeError. The next
   call uses the state reached before the error. Only successful writes
   appear in the log, in execution order. -/
namespace ECMA.Effect
open Primitive

-- The statement evaluator uses expressions with an empty procedure
-- table. Interpret the saved frames as continuations to prove that a
-- terminating small-step run always has a computable result.
namespace Continuation

private def pending (ρ : Env) (f : CallTarget) (vs : List Value) : List Expr → Eval.Answer
  | [] => match f with
    | .direct (some fn) => Eval.expr [] (Eval.eval [] 0) (fn.enter vs.reverse) fn.body
    | .direct none => some (.error .typeError)
    | .prim op => native op vs.reverse
  | e :: es => Eval.seq (Eval.expr [] (Eval.eval [] 0) ρ e) fun v =>
      pending ρ f (v :: vs) es

private theorem shadow (ρ : Env) (vs : List Value) (es : List Expr) :
    pending ρ (.direct none) vs es = Eval.args [] (Eval.eval [] 0) ρ (.direct none) vs es := by
  induction es generalizing vs with
  | nil => rfl
  | cons e es ih => simp only [pending, Eval.args, ih]

private theorem primitive (ρ : Env) (op : Intrinsic) (vs : List Value) (es : List Expr) :
    pending ρ (.prim op) vs es = Eval.args [] (Eval.eval [] 0) ρ (.prim op) vs es := by
  induction es generalizing vs with
  | nil => rfl
  | cons e es ih => simp only [pending, Eval.args, ih]

private def frame : Frame → Value → Eval.Answer
  | .unary op, v => unary op v
  | .left ρ op rhs, v => Eval.right op v (Eval.expr [] (Eval.eval [] 0) ρ rhs)
  | .right op x, v => binary op x v
  | .test ρ yes no, v => if truthy v then Eval.expr [] (Eval.eval [] 0) ρ yes
      else Eval.expr [] (Eval.eval [] 0) ρ no
  | .bind ρ name body, v => Eval.expr [] (Eval.eval [] 0) (ρ.push name v) body
  | .arg ρ f vs es, v => pending ρ f (v :: vs) es

private def continueWith : Stack → Eval.Answer → Eval.Answer
  | [], a => a
  | f :: k, a => continueWith k (Eval.seq a (frame f))

private theorem thrown (k : Stack) (e : Error) :
    continueWith k (some (.error e)) = some (.error e) := by
  induction k with
  | nil => rfl
  | cons _ _ ih => exact ih

private def answer : State → Eval.Answer
  | .eval ρ e k => continueWith k (Eval.expr [] (Eval.eval [] 0) ρ e)
  | .args ρ f vs es k => continueWith k (pending ρ f vs es)
  | .ret v k => continueWith k (some (.ok v))
  | .thrown e => some (.error e)

private theorem resumed (k : Stack) (c : Completion) :
    answer (resume k c) = continueWith k (some c) := by
  cases c with
  | ok => rfl
  | error => exact (thrown ..).symm

private theorem missing (ρ : Env) (n : Ident) : resolve [] ρ.file ρ.imports n = none := by
  unfold resolve
  split <;> rfl

private theorem step {s t : State} (h : Step [] s t) : answer s = answer t := by
  cases h <;> try rfl
  all_goals try rw [resumed]
  all_goals simp_all only [answer, continueWith, Eval.expr, Eval.seq, frame,
    Eval.right, thrown, missing, pending, shadow, primitive, ↓reduceIte, Bool.false_eq_true,
    reduceCtorEq]

theorem complete {ρ : Env} {e : Expr} {c : Completion} (h : Red [] (.eval ρ e []) c) :
    Eval.expr [] (Eval.eval [] 0) ρ e = some c := by
  suffices ∀ {st}, Red [] st c → answer st = some c from this h
  clear h
  intro st red
  induction red with
  | done | abrupt => rfl
  | step head _ ih => exact (step head).trans ih

end Continuation

variable {names : List Ident} {vars : Locals} {s : Store} {body : Stmt} {out : Finish}

theorem execute_complete (h : Exec names vars s body out) :
    execute names vars s body = some out := by
  induction h with
  | ret read | writeError read | bindError read | testError read =>
    simp only [execute, evaluate, Continuation.complete read, Option.map_some,
      Option.bind_eq_bind, Option.bind_some]
  | write read _ ih | bind read _ ih =>
    simp only [execute, evaluate, Continuation.complete read, Option.map_some,
      Option.bind_eq_bind, Option.bind_some, ih]
  | yes read truth _ ih | no read truth _ ih =>
    simp only [execute, evaluate, Continuation.complete read,
      Option.bind_eq_bind, Option.bind_some, truth, Bool.false_eq_true, ↓reduceIte, ih]

theorem execute_iff :
    execute names vars s body = some out ↔ Exec names vars s body out :=
  ⟨execute_sound, execute_complete⟩

variable {m : Script} {t : Task} {args : List Int}

theorem judge_true_iff :
    judge names t s args = some true ↔ Meets names t s args := by
  constructor
  · exact fun hit => (judge_iff hit).mpr rfl
  · rintro ⟨o, ran, f, vs, ask, check, verified, accepted⟩
    simp only [judge, invoke, execute_complete ran, Option.bind_eq_bind, Option.bind_some,
      ask, execute_complete verified, accepted, passed]

structure Call where
  name : Ident
  args : List Int

-- Lookup is independent of the task table and the truth of its checks.
-- Even an explicitly exported check is not an implementation entry point.
def Script.lookup (m : Script) (q : Call) : Option Decl :=
  m.decls.find? fun d =>
    d.name == q.name && d.exported && !specName d.name && q.args.length == d.params.length

def Available (m : Script) (q : Call) := ∃ d, m.lookup q = some d

def dispatch (m : Script) (s : Store) (q : Call) : Option Finish := do
  let d ← m.lookup q
  invoke m.names d s q.args

variable {q : Call} {d : Decl}

theorem Script.lookup_info (found : m.lookup q = some d) :
    d ∈ m.decls ∧ d.name = q.name ∧ d.exported = true ∧ specName d.name = false ∧
      q.args.length = d.params.length := by
  obtain ⟨⟨⟨name, offered⟩, ordinary⟩, arity⟩ :=
    (show ((d.name = q.name ∧ d.exported = true) ∧ specName d.name = false) ∧
        q.args.length = d.params.length by
      simpa only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] using List.find?_some found)
  exact ⟨List.mem_of_find?_eq_some found, name, offered, ordinary, arity⟩

theorem available_iff : Available m q ↔
    ∃ d ∈ m.decls, d.name = q.name ∧ d.exported = true ∧ specName d.name = false ∧
      q.args.length = d.params.length := by
  simp only [Available, ← Option.isSome_iff_exists, Script.lookup, List.find?_isSome,
    Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc]

theorem Correct.lookup (ok : Correct m) (found : m.lookup q = some d) :
    ∃ t ∈ m.tasks, t.fn = d ∧ Law m.names t := by
  obtain ⟨mem, _, _, ordinary, _⟩ := Script.lookup_info found
  obtain ⟨t, ht, part, valid, law, _⟩ := ok.each mem
  refine ⟨t, ht, ?_, law⟩
  rcases List.mem_cons.mp part with rfl | extra
  · rfl
  suffices specName d.name = true by simp [ordinary] at this
  simp only [specName, Bool.or_eq_true, List.isSuffixOf_iff_suffix]
  rcases List.mem_cons.mp extra with rfl | err
  · rw [valid.2.1]
    exact .inl (List.suffix_append ..)
  · rw [(valid.2.2.2.2 d err).1]
    exact .inr (List.suffix_append ..)

-- The caller receives only the completion. Private state stays internal.
inductive Client where
  | done
  | ask (q : Call) (next : Completion → Client)

def Response (c : Completion) : Prop :=
  (∃ n, c = .ok (.big n)) ∨ c = .error .rangeError

inductive Ready (m : Script) : Client → Prop where
  | done : Ready m .done
  | ask {q : Call} (allowed : Available m q) (rest : ∀ r, Response r → Ready m (next r)) :
      Ready m (.ask q next)

structure Event where
  call : Call
  before : Store
  out : Finish

def writes (events : List Event) := events.flatMap fun e => e.out.writes

def runPublic (m : Script) (s : Store) : Client → Option (List Event × Store)
  | .done => some ([], s)
  | .ask q next => do
    let out ← dispatch m s q
    let (events, last) ← runPublic m out.store (next out.result)
    some (⟨q, s, out⟩ :: events, last)

def Event.Ran (e : Event) (m : Script) : Prop :=
  ∃ d, m.lookup e.call = some d ∧ Invoked m.names d e.before e.call.args e.out

def Event.Valid (e : Event) (m : Script) : Prop :=
  ∃ t ∈ m.tasks, m.lookup e.call = some t.fn ∧
    Invoked m.names t.fn e.before e.call.args e.out ∧
    Accepted m.names t e.before e.call.args e.out

inductive History (m : Script) : Store → Client → List Event → Store → Prop where
  | done {s : Store} : History m s .done [] s
  | ask {q : Call} {s : Store} {out : Finish} (head : Event.Ran ⟨q, s, out⟩ m)
      (tail : History m out.store (next out.result) es last) :
      History m s (.ask q next) (⟨q, s, out⟩ :: es) last

variable {c : Client} {events : List Event} {last : Store} {e : Event}

theorem dispatch_iff : dispatch m s q = some out ↔ Event.Ran ⟨q, s, out⟩ m := by
  simp only [dispatch, Event.Ran, Option.bind_eq_bind, Option.bind_eq_some_iff, invoke,
    Invoked, execute_iff]

theorem runPublic_iff : runPublic m s c = some (events, last) ↔ History m s c events last := by
  constructor
  · induction c generalizing s events with
    | done => intro h; cases h; exact .done
    | ask q next ih =>
      rw [runPublic]
      intro hit
      obtain ⟨x, ran, hit⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨⟨_, _⟩, tail, result⟩ := Option.bind_eq_some_iff.mp hit
      cases result
      exact .ask (dispatch_iff.mp ran) (ih x.result tail)
  · intro ran
    induction ran with
    | done => rfl
    | ask head _ ih =>
      rw [runPublic, dispatch_iff.mpr head]
      simp only [Option.bind_eq_bind, Option.bind_some, ih]

theorem denied (absent : ¬ Available m q) (next : Completion → Client) :
    runPublic m s (.ask q next) = none := by
  have miss : m.lookup q = none := by
    cases found : m.lookup q with
    | none => rfl
    | some d => exact False.elim (absent ⟨d, found⟩)
  rw [runPublic, dispatch, miss]
  rfl

theorem Event.Ran.public (h : e.Ran m) :
    ∃ d ∈ m.decls, d.name = e.call.name ∧ d.exported = true ∧ specName d.name = false ∧
      e.call.args.length = d.params.length ∧ Invoked m.names d e.before e.call.args e.out := by
  obtain ⟨d, found, ran⟩ := h
  obtain ⟨mem, name, offered, ordinary, arity⟩ := Script.lookup_info found
  exact ⟨d, mem, name, offered, ordinary, arity, ran⟩

theorem Event.Ran.valid (h : e.Ran m) (ok : Correct m) : e.Valid m := by
  obtain ⟨d, found, ran⟩ := h
  obtain ⟨t, ht, rfl, law⟩ := ok.lookup found
  exact ⟨t, ht, found, ran, law.result (Script.lookup_info found).2.2.2.2 ran⟩

theorem Event.Valid.response (h : e.Valid m) : Response e.out.result := by
  obtain ⟨_, _, _, _, accepted⟩ := h
  exact accepted.outcome.imp_right And.left

-- A real, read-only check exists for this precise before/after pair.
theorem Event.Valid.checked (h : e.Valid m) (ok : Covered m) :
    ∃ t ∈ m.tasks, m.lookup e.call = some t.fn ∧
      judge m.names t e.before e.call.args = some true ∧
      ∃ f ∈ t.parts, ∃ vs, request m.names t e.before e.call.args e.out = some (f, vs) ∧
        invoke m.names f e.out.store vs = some (stop e.out.store (.ok (.bool true))) := by
  obtain ⟨t, ht, found, ran, accepted⟩ := h
  obtain ⟨f, hf, vs, req, yes⟩ := accepted.checked (ok.2.2.2.2 t ht)
  exact ⟨t, ht, found, judge_true_iff.mpr ⟨_, ran, accepted⟩,
    f, hf, vs, req, execute_complete yes⟩

theorem History.unique {es : List Event} {final : Store} (h : History m s c events last)
    (other : History m s c es final) : events = es ∧ last = final := by
  exact Prod.mk.inj (Option.some.inj ((runPublic_iff.mpr h).symm.trans (runPublic_iff.mpr other)))

theorem History.event (h : History m s c events last) (member : e ∈ events) : e.Ran m := by
  induction h with
  | done => cases member
  | ask head _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact head
    · exact ih later

theorem replay_append (s : Store) (xs ys : Trace) :
    replay s (xs ++ ys) = replay (replay s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons head tail ih => cases head; exact ih _

theorem History.replay (h : History m s c events last) :
    last = Effect.replay s (writes events) := by
  induction h with
  | done => rfl
  | ask head _ ih =>
    obtain ⟨_, _, ran⟩ := head
    simp only [writes, List.flatMap_cons, replay_append, ← Exec.replay ran]
    exact ih

-- At any occurrence, including duplicate calls, the previous writes
-- recover exactly the state used for this event's contract.
theorem History.before_event {earlier later : List Event} (h : History m s c events last)
    (position : events = earlier ++ e :: later) :
    e.before = Effect.replay s (writes earlier) := by
  induction earlier generalizing events s c with
  | nil =>
    subst events
    cases h
    rfl
  | cons first earlier ih =>
    cases h with
    | done => cases position
    | ask head tail =>
      obtain ⟨rfl, rest⟩ := List.cons.inj position
      obtain ⟨_, _, ran⟩ := head
      rw [ih tail rest]
      simp only [writes, List.flatMap_cons, replay_append, ← Exec.replay ran]

theorem History.written (h : History m s c events last) (scope : WellScoped m) :
    ∀ w ∈ writes events, w.1 ∈ m.names := by
  intro w hw
  obtain ⟨e, mem, observed⟩ := List.mem_flatMap.mp hw
  obtain ⟨d, hd, _, _, _, _, ran⟩ := (h.event mem).public
  exact scope.writes hd _ (Exec.written ran _ observed)

theorem History.frame (h : History m s c events last) (scope : WellScoped m) :
    ∀ x ∉ m.names, last x = s x := by
  intro x external
  rw [h.replay]
  exact replay_frame _ _ _ fun w hw eq => external (eq ▸ h.written scope w hw)

theorem Correct.history (ok : Correct m) (s : Store) (ready : Ready m c) :
    ∃ es final, History m s c es final := by
  induction ready generalizing s with
  | done => exact ⟨[], s, .done⟩
  | @ask next q allowed _ ih =>
    obtain ⟨d, found⟩ := allowed
    obtain ⟨t, ht, rfl, law⟩ := ok.lookup found
    obtain ⟨result, ran, accepted⟩ := law s q.args (Script.lookup_info found).2.2.2.2
    obtain ⟨es, final, tail⟩ := ih result.result (accepted.outcome.imp_right And.left) result.store
    exact ⟨_, _, .ask ⟨_, found, ran⟩ tail⟩

structure Certified (m : Script) (s : Store) (c : Client) (es : List Event) (final : Store) : Prop where
  history : History m s c es final
  valid : ∀ e ∈ es, e.Valid m
  replay : final = Effect.replay s (writes es)
  written : ∀ w ∈ writes es, w.1 ∈ m.names
  frame : ∀ x ∉ m.names, final x = s x

theorem Correct.certify (ok : Correct m) (scope : WellScoped m)
    (h : History m s c events last) : Certified m s c events last :=
  ⟨h, fun _ he => (h.event he).valid ok, h.replay, h.written scope, h.frame scope⟩

theorem Correct.clients (ok : Correct m) (scope : WellScoped m) (s : Store)
    (ready : Ready m c) :
    ∃ es final, runPublic m s c = some (es, final) ∧ Certified m s c es final := by
  obtain ⟨es, final, h⟩ := ok.history s ready
  exact ⟨es, final, runPublic_iff.mpr h, ok.certify scope h⟩

def runFile (reading : Option Script) (s : Store) (c : Client) :=
  reading.bind fun m => runPublic m s c

variable {ts js : List Nat}

theorem Corresponds.clients (pair : Corresponds ts js m) (ok : Correct m) (s : Store)
    (ready : Ready m c) :
    ∃ es final, runFile (readTS ts) s c = some (es, final) ∧
      runFile (readJS js) s c = some (es, final) ∧ Certified m s c es final ∧
      ∀ e ∈ es, Runs (readTS ts) e.call.name e.before e.call.args e.out ∧
        Runs (readJS js) e.call.name e.before e.call.args e.out := by
  obtain ⟨es, final, ran, proof⟩ := ok.clients pair.scoped s ready
  refine ⟨es, final, by rw [pair.1]; exact ran, by rw [pair.2]; exact ran, proof, ?_⟩
  intro e he
  obtain ⟨d, hd, name, _, _, arity, step⟩ := (proof.history.event he).public
  exact ⟨⟨m, pair.1, d, hd, name, arity, step⟩, ⟨m, pair.2, d, hd, name, arity, step⟩⟩

-- Clients choose whether to continue after an abrupt completion. Aborting
-- preserves every committed write of the last invocation as well.
def Client.batch : List Call → Client
  | [] => .done
  | q :: qs => .ask q fun _ => batch qs

def Client.stopOnError : List Call → Client
  | [] => .done
  | q :: qs => .ask q fun
    | .ok _ => stopOnError qs
    | .error _ => .done

variable {calls : List Call}

theorem Ready.batch (available : ∀ q ∈ calls, Available m q) : Ready m (.batch calls) := by
  induction calls with
  | nil => exact .done
  | cons _ _ ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp available
    exact .ask head (fun _ _ => ih tail)

theorem Ready.stopOnError (available : ∀ q ∈ calls, Available m q) :
    Ready m (.stopOnError calls) := by
  induction calls with
  | nil => exact .done
  | cons _ _ ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp available
    rw [Client.stopOnError]
    refine .ask head ?_
    intro r _
    cases r with
    | ok => exact ih tail
    | error => exact .done

theorem History.batch (h : History m s (.batch calls) events last) :
    events.map Event.call = calls := by
  induction calls generalizing events s with
  | nil => rw [Client.batch] at h; cases h; rfl
  | cons q qs ih =>
    rw [Client.batch] at h
    cases h with
    | ask _ tail => rw [List.map_cons, ih tail]

def Event.Normal (e : Event) : Prop := ∃ n, e.out.result = .ok (.big n)

def Stopped (calls : List Call) (es : List Event) (final : Store) : Prop :=
  (es.map Event.call = calls ∧ ∀ e ∈ es, e.Normal) ∨
  ∃ before failed rest, es = before ++ [failed] ∧
    calls = before.map Event.call ++ failed.call :: rest ∧
    (∀ e ∈ before, e.Normal) ∧ failed.out.result = .error .rangeError ∧ final = failed.out.store

theorem History.stopOnError (h : History m s (.stopOnError calls) events last) (ok : Correct m) :
    Stopped calls events last := by
  induction calls generalizing events s with
  | nil =>
    rw [Client.stopOnError] at h
    cases h
    exact .inl ⟨rfl, by simp⟩
  | cons q qs ih =>
    rw [Client.stopOnError] at h
    cases h with
    | @ask _ _ _ _ _ result head tail =>
      rcases (head.valid ok).response with ⟨x, done⟩ | fail
      · change result.result = .ok (.big x) at done
        rw [done] at tail
        rcases ih tail with ⟨same, ordinary⟩ | ⟨before, failed, rest, rfl, split, ordinary, err, endAt⟩
        · exact .inl ⟨congrArg (q :: ·) same, List.forall_mem_cons.mpr ⟨⟨x, done⟩, ordinary⟩⟩
        · exact .inr ⟨⟨q, s, result⟩ :: before, failed, rest, rfl, congrArg (q :: ·) split,
            List.forall_mem_cons.mpr ⟨⟨x, done⟩, ordinary⟩, err, endAt⟩
      · change result.result = .error .rangeError at fail
        rw [fail] at tail
        cases tail
        exact .inr ⟨[], _, qs, rfl, rfl, by simp, fail, rfl⟩

theorem Correct.batch (ok : Correct m) (scope : WellScoped m) (s : Store)
    (available : ∀ q ∈ calls, Available m q) :
    ∃ es final, runPublic m s (.batch calls) = some (es, final) ∧
      Certified m s (.batch calls) es final ∧ es.map Event.call = calls := by
  obtain ⟨es, final, ran, proof⟩ := ok.clients scope s (Ready.batch available)
  exact ⟨es, final, ran, proof, proof.history.batch⟩

theorem Correct.stopOnError (ok : Correct m) (scope : WellScoped m) (s : Store)
    (available : ∀ q ∈ calls, Available m q) :
    ∃ es final, runPublic m s (.stopOnError calls) = some (es, final) ∧
      Certified m s (.stopOnError calls) es final ∧ Stopped calls es final := by
  obtain ⟨es, final, ran, proof⟩ := ok.clients scope s (Ready.stopOnError available)
  exact ⟨es, final, ran, proof, proof.history.stopOnError ok⟩

-- Lift a one-call transition law to a fold over any finite input stream.
-- The projection may include multiple cells, and the transition can depend
-- on the input. The update example can track both the visit count and the
-- last successfully computed quotient despite intervening exceptions.
theorem History.batch_fold {α β : Type} (encode : α → Call) {xs : List α}
    (h : History m s (.batch (xs.map encode)) events last)
    (observe : Store → β) (advance : β → α → β)
    (change : ∀ old x result, Event.Ran ⟨encode x, old, result⟩ m →
      observe result.store = advance (observe old) x) :
    observe last = xs.foldl advance (observe s) := by
  induction xs generalizing s events with
  | nil => simp only [List.map_nil, Client.batch] at h; cases h; rfl
  | cons x xs ih =>
    simp only [List.map_cons, Client.batch] at h
    cases h with
    | ask head tail => rw [List.foldl_cons, ← change _ _ _ head, ih tail]

def Call.unary (name : Ident) (n : Int) : Call := ⟨name, [n]⟩

variable {name : Ident}

theorem Correct.updates {α : Type} (ok : Correct m) (scope : WellScoped m) (s : Store)
    (xs : List Int) (publicFn : ∀ n, m.lookup (.unary name n) = some d)
    (observe : Store → α) (advance : α → Int → α)
    (change : ∀ old x result, Invoked m.names d old [x] result →
      observe result.store = advance (observe old) x) :
    ∃ es final, runPublic m s (.batch (xs.map (.unary name))) = some (es, final) ∧
      Certified m s (.batch (xs.map (.unary name))) es final ∧
      es.map Event.call = xs.map (.unary name) ∧ observe final = xs.foldl advance (observe s) := by
  have available : ∀ q ∈ xs.map (.unary name), Available m q := by
    intro q mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, publicFn x⟩
  obtain ⟨es, final, ran, proof, order⟩ := ok.batch scope s available
  refine ⟨es, final, ran, proof, order, proof.history.batch_fold _ observe advance ?_⟩
  rintro old x result ⟨f, found, body⟩
  obtain rfl := Option.some.inj (found.symm.trans (publicFn x))
  exact change old x result body

theorem Correct.increments (ok : Correct m) (scope : WellScoped m) (s : Store)
    (xs : List Int) (publicFn : ∀ n, m.lookup (.unary name n) = some d) (cell : Ident)
    (change : ∀ old x result, Invoked m.names d old [x] result →
      result.store cell = old cell + 1) :
    ∃ es final, runPublic m s (.batch (xs.map (.unary name))) = some (es, final) ∧
      Certified m s (.batch (xs.map (.unary name))) es final ∧
      es.map Event.call = xs.map (.unary name) ∧ final cell = s cell + xs.length := by
  obtain ⟨es, final, ran, proof, order, count⟩ :=
    ok.updates scope s xs publicFn (· cell) (fun a _ => a + 1) change
  refine ⟨es, final, ran, proof, order, count.trans ?_⟩
  generalize s cell = n
  suffices ∀ ys : List Int, ∀ i : Int,
      ys.foldl (fun a _ => a + 1) i = i + ys.length from this xs n
  intro ys
  induction ys with
  | nil => simp
  | cons _ ys ih =>
    intro i
    rw [List.foldl_cons, ih, List.length_cons, Int.natCast_succ]
    omega

end ECMA.Effect
