import AsyncArrayClose

/- Search a stable dense bigint array. The only code inside the loop
   is a pure total predicate and an early return or an assignment to
   the result followed by break. Full exhaustion does not close. -/
namespace ECMA.AsyncArrayFind
open Objects
open AsyncFunctions (Body runSegment advance)
open AsyncArrayFold (Ready base pair wrapper config record finish heap
  continued cursorCalls index)

def visit (mode : ExitMode) (test : Int → Bool) (fallback : Int) : Val → ForAwait.Visit Int
  | .prim (.big x) =>
    if test x then
      match mode with
      | .viaBreak => .leave x
      | .viaReturn => .returned (.big x)
    else .more fallback
  | _ => .statement (.perform unsupported .ret) (fun _ => .leave fallback)

def body (xs : List Int) (mode : ExitMode) (test : Int → Bool) (fallback : Int) : Body :=
  ForAwait.forAwait (config xs) 10 (xs.length+1) fallback (visit mode test) finish

def execute (xs : List Int) (mode : ExitMode) (test : Int → Bool) (fallback : Int) (jobs : Nat) :=
  AsyncFunctions.run (config xs).host (body xs mode test fallback) jobs
    (AsyncArrayFold.initial xs.length)

def pulls (xs : List Int) (test : Int → Bool) :=
  (xs.takeWhile (fun x => !test x)).length + 1

def closes (xs : List Int) (test : Int → Bool) := if (xs.find? test).isSome then 1 else 0

def turns (xs : List Int) (test : Int → Bool) := 2 * pulls xs test + closes xs test

def output (xs : List Int) (test : Int → Bool) (fallback : Int) :=
  (xs.find? test).getD fallback

-- Resolving a boxed close result necessarily gets "then" at the
-- reserved wrapper reference. Ordinary pulls never use this reference.
def closeCount (n : Nat) (s : AsyncFunctions.State) :=
  s.world.events.countP fun
    | .getThen r => r == wrapper n 0
    | _ => false

def iterate (xs : List Int) (mode : ExitMode) (test : Int → Bool) :=
  ForAwait.loop (config xs) record (visit mode test) finish

def inspect (xs : List Int) (mode : ExitMode) (test : Int → Bool) (rem : Nat) (a : Int) :=
  ForAwait.inspect (config xs) (finish a) fun v =>
    (visit mode test a v).exec (config xs) record (iterate xs mode test rem) finish

theorem iterate_step (xs : List Int) (mode : ExitMode) (test : Int → Bool) (rem : Nat) (a : Int) :
    iterate xs mode test (rem+1) a =
      ForAwait.pull (config xs) record rem (inspect xs mode test rem a) :=
  by rw [iterate,ForAwait.loop]; rfl

theorem acquire (xs : List Int) (mode : ExitMode) (test : Int → Bool) (a : Int) :
    runSegment (config xs).host (pair xs.length) (body xs mode test a)
      (AsyncArrayFold.entered xs.length) =
    runSegment (config xs).host (pair xs.length) (iterate xs mode test (xs.length+1) a)
      (AsyncArrayFold.acquired xs.length) := by rfl'

structure Returned (n i : Nat) (s t : AsyncFunctions.State) (reads closed jobs : Nat)
    (y : Int) : Prop where
  settled : t.world.promises (base n) = some (.fulfilled (.big y))
  idle : t.world.jobs = []
  count : t.nextTag = s.nextTag + jobs
  calls : cursorCalls t = cursorCalls s ++ List.replicate reads (21,11)
  position : index t.world.heap = some (i+reads)
  close : closeCount n t = closeCount n s + closed

section
variable {xs : List Int} {s t : AsyncFunctions.State} {i rem : Nat}
    {item : Option Int} {k : Val → Body} {reads closedCount jobs : Nat} {y : Int}

theorem continued_pristine (pristine : s.world.heap 11 = heap 11) :
    (continued xs s i rem item k).world.heap 11 = heap 11 := by
  have nw : 11 ≠ wrapper xs.length (rem+1) := by unfold wrapper; omega
  have nr : 11 ≠ AsyncArrayFold.raw i := by unfold AsyncArrayFold.raw; omega
  change put (AsyncArrayFold.pulled s.world.heap i item) (wrapper xs.length (rem+1)) _ 11 = _
  simp [AsyncArrayFold.pulled,nw,nr,pristine]

theorem continued_count :
    closeCount xs.length (continued xs s i rem item k) = closeCount xs.length s := by
  have distinct : (wrapper xs.length (rem+1) == wrapper xs.length 0) = false :=
    beq_eq_false_iff_ne.mpr (mt AsyncArrayFold.wrapper_unique.mp (Nat.succ_ne_zero _))
  simp [closeCount,continued,AsyncArrayFold.delivered,AsyncArrayFold.noticed,AsyncArrayFold.boxed,
    AsyncArrayFold.popped,AsyncFunctions.State.clear,AsyncArrayFold.waiting,
    AsyncArrayFold.waitingValue,AsyncFunctions.paused,AsyncFunctions.primitiveWorld,
    AsyncFunctions.State.save,Promises.State.objects,Promises.State.putStatus,Promises.State.record,
    Promises.State.mark,AsyncArrayFold.observed,ForAwait.changed,AsyncArrayFold.opened,distinct]

theorem after_close_count (n : Nat) (mode : ExitMode) (y : Int) :
    closeCount n (afterClose n s mode y) = closeCount n s + 1 := by
  simp [closeCount,afterClose,AsyncArrayFold.popped,waitingClose,closed,AsyncArrayFold.noticed,
    AsyncArrayFold.boxed,AsyncArrayFold.opened,AsyncFunctions.State.clear,AsyncFunctions.State.save,
    Promises.State.record,Promises.State.putStatus,Promises.State.objects,Promises.State.mark]

theorem Returned.extend
    (rest : Returned xs.length (i+1) (continued xs s i rem item k) t reads closedCount jobs y) :
    Returned xs.length i s t (reads+1) closedCount (jobs+2) y := by
  refine ⟨rest.settled,rest.idle,?_,?_,?_,?_⟩
  · have cnt : t.nextTag = s.nextTag+2+jobs := rest.count
    omega
  · rw [rest.calls,AsyncArrayFold.continued_calls,List.replicate_succ,List.append_assoc]
    rfl
  · rw [rest.position,show i+1+reads = i+(reads+1) by omega]
  · rw [rest.close,continued_count]

theorem terminate (a : Int) (ready : Ready xs.length i s) :
    ∃ t, runSegment (config xs).host (pair xs.length) (finish a) s = some t ∧
      Returned xs.length i s t 0 0 0 a := by
  have pending : (s.world.mark (pair xs.length) true).promises (base xs.length) =
      some (.pending []) := ready.pending
  rw [finish,Body.ret,runSegment,AsyncFunctions.exitOutcome,Promises.forward,
    Promises.resolve,Promises.claim_open _ ready.unused]
  change ∃ t, Option.bind (Promises.settle (base xs.length) (.ok (.big a))
    (s.world.mark (pair xs.length) true)) _ = some t ∧ _
  rw [Promises.settle_fifo _ pending]
  refine ⟨_,rfl,?_,?_,rfl,?_,ready.position,?_⟩
  · simp [Promises.State.record,Promises.Status.settled]
  · simp [Promises.State.mark,ready.idle]
  · simp [cursorCalls,Promises.State.record,Promises.State.putStatus,Promises.State.mark]
  · simp [closeCount,Promises.State.record,Promises.State.putStatus,Promises.State.mark]

theorem close_returns (mode : ExitMode) (a : Int) (ready : Ready xs.length i s)
    (pristine : s.world.heap 11 = heap 11) :
    ∃ t, (runSegment (config xs).host (pair xs.length) (closing xs mode a) s >>=
      advance (config xs).host 1) = some t ∧ Returned xs.length i s t 0 1 1 a := by
  obtain ⟨t,done,returned⟩ := terminate (xs := xs) a (after_close_ready mode a ready)
  refine ⟨t,?_,returned.settled,returned.idle,returned.count,?_,returned.position,?_⟩
  · simp [close_pauses mode a ready pristine,advance,close_job mode a done]
  · rw [returned.calls,after_close_calls]
  · rw [returned.close,after_close_count,Nat.add_zero]

end
end ECMA.AsyncArrayFind
