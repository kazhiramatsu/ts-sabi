import PromiseChainLaws

/- ECMA-262 §27.2.5.3. The cleanup takes no arguments. A throw rejects
   the target immediately. On a normal result PromiseResolve creates a
   wrapper, then installs a value thunk or thrower. The target follows
   the promise returned by that then call. In this closed chain there is
   no outside job, so the three internal jobs run before the next link.
   Their separate states remain observable through cleanupTurns. -/
namespace ECMA.PromiseChains
open Objects Promises

inductive Cleanup where
  | empty
  | body (code : ActionCode)
  deriving DecidableEq

def Cleanup.ofResult : Result → Except Int Primitive.Value
  | .success n => .ok (.big n)
  | .failure e => .error e

def Cleanup.eval (env : Effect.Store) : Cleanup → Except Int Primitive.Value
  | .empty => .ok .undef
  | .body code => ofResult (code.eval env)

def Cleanup.restore (input : Result) : Except Int Primitive.Value → Result
  | .ok _ => input
  | .error e => .failure e

-- Expose conditional completion to subsequent catch or then handlers.
theorem Cleanup.restore_empty (input : Result) :
    restore input (.ok .undef) = input := rfl

theorem Cleanup.restore_success (input : Result) (n : Int) :
    restore input (ofResult (.success n)) = input := rfl

theorem Cleanup.restore_failure (input : Result) (e : Int) :
    restore input (ofResult (.failure e)) = .failure e := rfl

theorem Cleanup.restore_branch (input : Result) (c : Prop) [Decidable c] (a b : Result) :
    restore input (ofResult (if c then a else b)) =
      if c then restore input (ofResult a) else restore input (ofResult b) := by
  split <;> rfl

inductive Stage where
  | action (link : Link)
  | cleanup (code : Cleanup)
  deriving DecidableEq

-- Both thenFinally and catchFinally register handlers. Their callback
-- bodies are dispatched by cleanupTurns using the saved outcome.
def Stage.link : Stage → Link
  | .action l => l
  | .cleanup code =>
    let action := match code with
      | .empty => ActionCode.ret (.big 0)
      | .body body => body
    .thenCall (some ⟨[], action⟩) (some ⟨[], action⟩)

def Stage.eval (env : Effect.Store) (input : Result) : Stage → Result
  | .action l => l.eval env input
  | .cleanup code => Cleanup.restore input (code.eval env)

def Sequence.eval (env : Effect.Store) : Result → List Stage → Result
  | input, [] => input
  | input, stage :: rest => Sequence.eval env (stage.eval env input) rest

def one (h : Host) (s : World) : Option World := do
  let (next, none) ← Promises.step h s | none
  return next

-- A captured return or throw as a callable primitive. It has no heap
-- effects and can only be invoked by the jobs of its containing stage.
def carry (out : Outcome) : Host :=
  { callable := fun _ => true, handler := fun _ _ heap => some ⟨heap, out, []⟩ }

structure Turns where
  previous : List World
  last : World

def cleanupTurns (s : World) (cleanup : Except Int Primitive.Value) : Option Turns := do
  let [.reaction (.handlers _ _ _) saved] := s.jobs | none
  match cleanup with
  | .error e => return ⟨[], ← one (carry (.error (.thrown (.big e)))) s⟩
  | .ok value =>
    -- The two synchronous operations inside the cleanup handler append
    -- the thunk behind the current head. Dispatching the head then adds
    -- the thenable job behind that thunk.
    let n := s.next
    let h := carry saved
    let (wrapper, prepared) ← promiseResolve h (promise n) (.prim value) s
    let inner := promise (n+1)
    let attached ← chain h wrapper inner (.ref (onFulfilled n)) .undef prepared
    let first ← one (carry (.ok (.ref inner))) attached
    let second ← one h first
    let third ← one h second
    let last ← one h third
    return ⟨[first, second, third], last⟩

def Sequence.advance (env : Effect.Store) (links : List Link) : List Stage → World → Option World
  | [], s => some s
  | .action _ :: rest, s => one (host env links) s >>= Sequence.advance env links rest
  | .cleanup cleanup :: rest, s => do
    let turns ← cleanupTurns s (cleanup.eval env)
    Sequence.advance env links rest turns.last

def Sequence.run (env : Effect.Store) (input : Result) (stages : List Stage) : Option World :=
  let links := stages.map Stage.link
  start env input links >>= Sequence.advance env links stages

namespace Finally

def chosen (ok err : Option Ref) : Outcome → Option Ref
  | .ok _ => ok
  | .error _ => err

def invoked (s : World) (jobs : List Job) (f : Ref) (arg : Outcome) : World :=
  {s.record (.handler f arg) with jobs}

theorem handler {s : World} {jobs : List Job} {pair : Resolver} {ok err : Option Ref}
    {arg : Outcome} {f : Ref} (out : Outcome)
    (head : s.jobs = .reaction (.handlers pair ok err) arg :: jobs)
    (fn : chosen ok err arg = some f) :
    one (carry out) s = forward (carry out) pair out (invoked s jobs f arg) := by
  cases arg <;> simp only [chosen] at fn <;> subst_vars <;>
    simp [one, Promises.step, head, dispatch, runHandler, carry, Promises.State.objects,
      Promises.State.record, invoked, Option.bind_assoc]

def wrapped (s : World) (value : Primitive.Value) : World :=
  let n := s.next
  let target := promise n
  let r := resolver n
  let fresh := (s.putStatus target (.pending [])).mark r false
  let w := {fresh with next := n+1}
  ((w.mark r true).putStatus target (.fulfilled (.prim value))).record (.settle target (.ok (.prim value)))

theorem wrap {s : World} {last : Nat} (free : Space last s) (h : Host) (v : Primitive.Value) :
    promiseResolve h (promise s.next) (.prim v) s = some (promise s.next, wrapped s v) := by
  simp [promiseResolve, create, issue, Promises.resolve, claim, resolveValue, settle, wrapped, resolver,
    Promises.State.putStatus, Promises.State.mark, Promises.State.record, Status.settled,
    _root_.guard, free.promises _ .refl, free.cells _ .refl]
  rfl

def thunkJob (n : Nat) (v : Primitive.Value) : Job :=
  .reaction (.handlers (resolver (n+1)) (some (onFulfilled n)) none) (.ok (.prim v))

def prepared (s : World) (v : Primitive.Value) : World :=
  let n := s.next
  let w := (wrapped s v).putStatus (promise (n+1)) (.pending [])
  { w.mark (resolver (n+1)) false with next := n+2, jobs := s.jobs ++ [thunkJob n v] }

theorem prepare {s : World} {last : Nat} (free : Space last s) (out : Outcome)
    (v : Primitive.Value) :
    chain (carry out) (promise s.next) (promise (s.next+1)) (.ref (onFulfilled s.next)) .undef
      (wrapped s v) = some (prepared s v) := by
  have future : s.next + 1 ≠ s.next := Nat.ne_of_gt (Nat.lt_succ_self _)
  simp [chain, create, issue, wrapped, resolver, prepared, thunkJob, Host.function?, carry, Val.undef,
    Promises.State.mark, Promises.State.putStatus, Promises.State.record, register, _root_.guard,
    promise_ne future, promise_ne future.symm,
    free.promises _ (Nat.le_succ s.next), free.cells _ (Nat.le_succ s.next)]
  rfl


def followJob (k n : Nat) : Job := .thenable (promise k) (promise (n+1)) 0

def first (s : World) (v : Primitive.Value) (k : Nat) (fn : Ref) (arg : Outcome) : World :=
  let n := s.next
  let t := invoked (prepared s v) [thunkJob n v] fn arg
  { (t.mark (resolver k) true).record (.getThen (promise (n+1))) with
    jobs := [thunkJob n v, followJob k n] }

theorem first_step {s : World} {k : Nat} {ok err : Option Ref} {fn : Ref} {arg : Outcome}
    (v : Primitive.Value) (old : k < s.next) (openPair : s.cells k = some (promise k, false))
    (head : s.jobs = [.reaction (.handlers (resolver k) ok err) arg])
    (select : chosen ok err arg = some fn) :
    one (carry (.ok (.ref (promise (s.next+1))))) (prepared s v) = some (first s v k fn arg) := by
  have queued : (prepared s v).jobs =
      .reaction (.handlers (resolver k) ok err) arg :: [thunkJob s.next v] := by
    simp [prepared, head]
  rw [handler _ queued select]
  let w := invoked (prepared s v) [thunkJob s.next v] fn arg
  have unused : w.cells (resolver k).cell = some ((resolver k).promise, false) := by
    simp [w, invoked, prepared, wrapped, resolver, Promises.State.record, Promises.State.mark,
      Promises.State.putStatus, Nat.ne_of_lt old, Nat.ne_of_lt (Nat.lt_succ_of_lt old), openPair]
  have diff : promise (s.next+1) ≠ (resolver k).promise := promise_ne (by omega)
  have native : (w.promises (promise (s.next+1))).isSome := by
    simp [w, invoked, prepared, Promises.State.record, Promises.State.mark]
  exact native_adoption _ unused diff native

def complete (pair : Resolver) (out : Result) (rs : List Reaction) (s : World) : World :=
  let w := (s.mark pair true).putStatus pair.promise (.settled out.outcome)
  {w.record (.settle pair.promise out.outcome) with jobs := s.jobs ++ rs.map (fun r => .reaction r out.outcome)}

theorem completes {s : World} {pair : Resolver} {rs : List Reaction} (h : Host) (out : Result)
    (unused : s.cells pair.cell = some (pair.promise, false))
    (waiting : s.promises pair.promise = some (.pending rs)) :
    forward h pair out.outcome s = some (complete pair out rs s) := by
  have direct : forward h pair out.outcome s =
      settle pair.promise out.outcome (s.mark pair true) := by
    cases out <;> exact claim_open _ unused
  rw [direct]
  exact settle_fifo _ (s := s.mark pair true) waiting

def second (s : World) (v : Primitive.Value) (k : Nat) (fn : Ref) (input : Result) : World :=
  let n := s.next
  let w := invoked (first s v k fn input.outcome) [followJob k n] (onFulfilled n) (.ok (.prim v))
  complete (resolver (n+1)) input [] w

theorem second_step (s : World) (v : Primitive.Value) (k : Nat) (fn : Ref) (input : Result)
    (old : k < s.next) :
    one (carry input.outcome) (first s v k fn input.outcome) = some (second s v k fn input) := by
  have head : (first s v k fn input.outcome).jobs =
      .reaction (.handlers (resolver (s.next+1)) (some (onFulfilled s.next)) none) (.ok (.prim v)) ::
        [followJob k s.next] := rfl
  rw [handler _ head (show chosen _ _ _ = some (onFulfilled s.next) from rfl)]
  apply completes (rs := [])
  · simp [first, invoked, prepared, resolver, Promises.State.record, Promises.State.mark,
      Nat.ne_of_gt (Nat.lt_succ_of_lt old)]
  · simp [first, invoked, prepared, resolver, Promises.State.record, Promises.State.mark]

def adoptPair (s : World) (k : Nat) : Resolver := ⟨promise k, s.next+2⟩

def third (s : World) (v : Primitive.Value) (k : Nat) (fn : Ref) (input : Result) : World :=
  let pair := adoptPair s k
  let w := (second s v k fn input).mark pair false
  {w.record (.callThen (promise (s.next+1)) 0 pair) with
    next := s.next+3, jobs := [.reaction (.adopt pair) input.outcome]}

theorem third_step {s : World} {last : Nat} (free : Space last s)
    (v : Primitive.Value) (k : Nat) (fn : Ref) (input : Result) (old : k < s.next) :
    one (carry input.outcome) (second s v k fn input) = some (third s v k fn input) := by
  let w := {(second s v k fn input) with jobs := []}
  have tail : (second s v k fn input).jobs =
      [.thenable (promise k) (promise (s.next+1)) (carry input.outcome).promiseThen] := rfl
  have vacant : w.cells w.next = none := by
    have diff : s.next + 2 ≠ k := by omega
    simp [w, second, first, complete, invoked, prepared, wrapped, resolver, Promises.State.mark,
      Promises.State.record, Promises.State.putStatus, diff, free.cells (s.next+2) (by omega)]
  have issued : issue (promise k) w = some
      (adoptPair s k, {w.mark (adoptPair s k) false with next := w.next + 1}) := by
    simp only [issue, vacant, Option.isNone_none, _root_.guard, ↓reduceIte]
    rfl
  have settled : w.promises (promise (s.next+1)) = some (.settled input.outcome) := by
    simp [w, second, complete, resolver, Promises.State.record]
  have adopted := adopt_settled (carry input.outcome) issued settled
  simp only [one, Promises.step, tail, dispatch, Option.bind_eq_bind]
  rw [adopted]
  rfl

def last (s : World) (v : Primitive.Value) (k : Nat) (fn : Ref) (input : Result) (tail : List Link) :
    World :=
  complete (adoptPair s k) input (front k tail) {(third s v k fn input) with jobs := []}

theorem last_step (s : World) (v : Primitive.Value) (k : Nat) (fn : Ref) (input : Result)
    (tail : List Link) (old : k < s.next)
    (waiting : s.promises (promise k) = some (.pending (front k tail))) :
    one (carry input.outcome) (third s v k fn input) = some (last s v k fn input tail) := by
  let w := {(third s v k fn input) with jobs := []}
  have head : (third s v k fn input).jobs = [.reaction (.adopt (adoptPair s k)) input.outcome] := rfl
  have unused : w.cells (adoptPair s k).cell = some ((adoptPair s k).promise, false) := by
    simp [w, third, Promises.State.record]
  have pending : w.promises (adoptPair s k).promise = some (.pending (front k tail)) := by
    simp [w, third, second, first, complete, invoked, prepared, wrapped, resolver, adoptPair,
      Promises.State.mark, Promises.State.record, Promises.State.putStatus,
      promise_ne (Nat.ne_of_lt old), promise_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt old)), waiting]
  have done := completes (carry input.outcome) input unused pending
  simp only [one, Promises.step, head, dispatch, Option.bind_eq_bind]
  rw [done]
  rfl

-- Internal slots above the last source promise may be changed freely.
theorem transfer {i : Nat} {tail : List Link} {s t : World}
    (pending : Pending i tail s) (same : ∀ j, i < j → j ≤ i + tail.length →
      t.cells j = s.cells j ∧ t.promises (promise j) = s.promises (promise j)) :
    Pending i tail t := by
  induction tail generalizing i with
  | nil => trivial
  | cons l tail ih =>
    obtain ⟨cell, status, rest⟩ := pending
    simp only [List.length_cons] at same
    have next := same (i+1) (Nat.lt_succ_self i) (by omega)
    exact ⟨next.1.trans cell, next.2.trans status, ih rest (fun j lt bound => same j (by omega) (by omega))⟩

theorem restored {s : World} {k : Nat} {tail : List Link} (v : Primitive.Value)
    (fn : Ref) (input : Result) (free : Space (k + tail.length) s) (pending : Pending k tail s) :
    Ready k input tail (last s v k fn input tail) := by
  have upper := free.above
  refine ⟨?_, rfl, transfer pending ?_, ?_⟩
  · simp [last, complete, Promises.State.record, adoptPair]
  · intro j gt le
    have lt : j < s.next := by omega
    have lt1 := Nat.lt_succ_of_lt lt
    have lt2 := Nat.lt_succ_of_lt lt1
    simp [last, third, second, first, complete, invoked, prepared, wrapped, resolver, adoptPair,
      Promises.State.mark, Promises.State.record, Promises.State.putStatus,
      Nat.ne_of_lt lt, Nat.ne_of_lt lt1, Nat.ne_of_lt lt2, Nat.ne_of_gt gt,
      promise_ne (Nat.ne_of_gt gt), promise_ne (Nat.ne_of_lt lt), promise_ne (Nat.ne_of_lt lt1)]
  · refine ⟨show k + tail.length < s.next+3 by omega, ?_, ?_⟩
    · intro j le
      change s.next+3 ≤ j at le
      simp [last, third, second, first, complete, invoked, prepared, wrapped, resolver, adoptPair,
        Promises.State.mark, Promises.State.record, Promises.State.putStatus,
        promise_ne (show j ≠ k by omega), promise_ne (show j ≠ s.next by omega),
        promise_ne (show j ≠ s.next+1 by omega), free.promises j (by omega)]
    · intro j le
      change s.next+3 ≤ j at le
      simp [last, third, second, first, complete, invoked, prepared, wrapped, resolver, adoptPair,
        Promises.State.mark, Promises.State.record, Promises.State.putStatus,
        show j ≠ k by omega, show j ≠ s.next by omega, show j ≠ s.next+1 by omega,
        show j ≠ s.next+2 by omega, free.cells j (by omega)]

theorem overrides {s : World} {k : Nat} {tail : List Link} (err : Int)
    (fn : Ref) (input : Result) (free : Space (k + tail.length) s) (pending : Pending k tail s) :
    Ready k (.failure err) tail (resolved k (.failure err) tail (invoked s [] fn input.outcome)) := by
  have upper := free.above
  refine ⟨?_, rfl, pending_transfer pending ?_, ?_⟩
  · simp [resolved, Promises.State.record]
  · intro j gt
    simp [resolved, invoked, Promises.State.record, Promises.State.mark, Promises.State.putStatus,
      resolver, Nat.ne_of_gt gt, promise_ne (Nat.ne_of_gt gt)]
  · refine ⟨upper, ?_, ?_⟩
    · intro j le
      change s.next ≤ j at le
      simp [resolved, invoked, Promises.State.record, Promises.State.mark, Promises.State.putStatus,
        promise_ne (show j ≠ k by omega), free.promises j le]
    · intro j le
      change s.next ≤ j at le
      simp [resolved, invoked, Promises.State.record, Promises.State.mark, Promises.State.putStatus,
        resolver, show j ≠ k by omega, free.cells j le]

end Finally

theorem cleanup_progress {i : Nat} {input : Result} {tail : List Link} {s : World}
    {code : Cleanup} (ready : Ready i input ((Stage.cleanup code).link :: tail) s)
    (result : Except Int Primitive.Value) :
    ∃ turns, cleanupTurns s result = some turns ∧
      turns.previous.length = (match result with | .ok _ => 3 | .error _ => 0) ∧
      Ready (i+1) (Cleanup.restore input result) tail turns.last := by
  have head : s.jobs = [.reaction (.handlers (resolver (i+1)) (some (onFulfilled i))
      (some (onRejected i))) input.outcome] := by
    simpa [Stage.link, Link.ok, Link.err, reaction, enqueued, front] using ready.queue
  let fn := match input with
    | .success _ => onFulfilled i
    | .failure _ => onRejected i
  have select : Finally.chosen (some (onFulfilled i)) (some (onRejected i)) input.outcome =
      some fn := by cases input <;> rfl
  have free : Space (i + 1 + tail.length) s := by
    rw [show i + 1 + tail.length = i + (tail.length + 1) by omega]
    exact ready.space
  have old : i + 1 < s.next := by have upper := free.above; omega
  obtain ⟨openPair, waiting, pending⟩ := ready.pending
  cases result with
  | error e =>
    let out := Result.failure e
    let t := Finally.invoked s [] fn input.outcome
    have failed := resolve_next (carry out.outcome) (i+1) out tail t openPair waiting rfl
    refine ⟨⟨[], resolved (i+1) out tail t⟩, ?_, rfl, Finally.overrides e fn input free pending⟩
    simp only [cleanupTurns, head, Finally.handler _ head select]
    change forward (carry (.error (.thrown (.big e)))) (resolver (i+1))
      (.error (.thrown (.big e))) (Finally.invoked s [] fn input.outcome) = _ at failed
    rw [failed]
    rfl
  | ok v =>
    let a := Finally.first s v (i+1) fn input.outcome
    let b := Finally.second s v (i+1) fn input
    let c := Finally.third s v (i+1) fn input
    let d := Finally.last s v (i+1) fn input tail
    refine ⟨⟨[a,b,c], d⟩, ?_, rfl, Finally.restored v fn input free pending⟩
    simp only [cleanupTurns, head, Finally.wrap free, Finally.prepare free,
      Finally.first_step v old openPair head select, Finally.second_step s v (i+1) fn input old,
      Finally.third_step free v (i+1) fn input old, Finally.last_step s v (i+1) fn input tail old waiting,
      Option.bind_eq_bind, Option.bind_some]
    rfl

theorem Sequence.finish (env : Effect.Store) {links : List Link} {stages : List Stage}
    {i : Nat} {input : Result} {s : World}
    (indexed : ∀ j, (stages.map Stage.link)[j]? = links[i+j]?)
    (ready : Ready i input (stages.map Stage.link) s) :
    ∃ t, Sequence.advance env links stages s = some t ∧
      t.promises (promise (i + stages.length)) = some (.settled (Sequence.eval env input stages).outcome) ∧
      t.jobs = [] := by
  induction stages generalizing i input s with
  | nil => exact ⟨s, rfl, ready.current, ready.queue⟩
  | cons stage tail ih =>
    have aligned : ∀ j, (tail.map Stage.link)[j]? = links[i+1+j]? := by
      intro j
      rw [show i + 1 + j = i + (j + 1) by omega]
      simpa using indexed (j+1)
    rw [List.length_cons, show i + (tail.length + 1) = i + 1 + tail.length by omega, Sequence.eval]
    cases stage with
    | action l =>
      have hit : links[i]? = some l := by simpa [Stage.link] using (indexed 0).symm
      obtain ⟨_, step, next⟩ := step_ready env hit (tail := tail.map Stage.link) ready
      obtain ⟨t, ran, status, idle⟩ := ih aligned next
      exact ⟨t, by simp [Sequence.advance, one, step, ran], status, idle⟩
    | cleanup code =>
      obtain ⟨_, stepped, _, next⟩ := cleanup_progress
        (code := code) (tail := tail.map Stage.link) ready (code.eval env)
      obtain ⟨t, ran, status, idle⟩ := ih aligned next
      exact ⟨t, by simp [Sequence.advance, stepped, ran], status, idle⟩

theorem Sequence.total (env : Effect.Store) (input : Result) (stages : List Stage) :
    ∃ t, Sequence.run env input stages = some t ∧
      t.promises (promise stages.length) = some (.settled (Sequence.eval env input stages).outcome) ∧
      t.jobs = [] := by
  obtain ⟨s, entered, ready⟩ := installed env input (stages.map Stage.link)
  obtain ⟨t, advanced, status, idle⟩ :=
    Sequence.finish env (links := stages.map Stage.link) (fun j => by simp) ready
  exact ⟨t, by simp [Sequence.run, entered, advanced], by simpa using status, idle⟩

end ECMA.PromiseChains
