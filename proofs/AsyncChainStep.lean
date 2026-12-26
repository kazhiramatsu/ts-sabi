import AsyncChainAdopt

/- Move one chain link while preserving the async function's resolver.
   Unlike an isolated chain, the terminal promise may already have an
   await or adoption reaction. A queued thenable job stays ahead of any
   new reaction from an ordinary then or catch call. -/
namespace ECMA.AsyncChains
open Objects Promises PromiseChains

section
variable {i : Nat} {input : PromiseChains.Result} {last : List Reaction} {o : Outer}
    {tail links : List Link} {l : Link} {s t : World}

theorem Frame.same (ok : Frame i tail last input o s)
    (ps : t.promises = s.promises) (cs : t.cells = s.cells) (clock : t.next = s.next) :
    Frame i tail last input o t := by
  refine ⟨ps ▸ ok.current, ok.waiting.transfer (fun _ _ _ => ⟨congrFun cs _,congrFun ps _⟩),
    ⟨clock ▸ ok.space.above,?_,?_⟩,⟨ok.outer.above,clock ▸ ok.outer.created,
      ok.outer.after,clock ▸ ok.outer.issued,cs ▸ ok.outer.cell,ps ▸ ok.outer.promise⟩⟩
  · intro j ge
    rw [ps]
    exact ok.space.promises j (clock ▸ ge)
  · intro j ge
    rw [cs]
    exact ok.space.cells j (clock ▸ ge)

theorem Frame.completes (h : Host) (out : PromiseChains.Result)
    (ok : Frame i (l :: tail) last input o s) :
    ∃ t, forward h (resolver (i+1)) out.outcome s = some t ∧
      Frame (i+1) tail last out o t ∧ t.jobs = s.jobs ++ jobs (i+1) out last tail := by
  have free := ok.space
  have old := ok.outer
  have bound : i+1+tail.length < s.next := by
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using free.above
  have held : Reserved (i+1+tail.length) o s := by
    rw [show i+1+tail.length = i+(l :: tail).length by simp; omega]
    exact old
  have gt := held.above
  have gc := held.after
  obtain ⟨cell,waiting,remaining⟩ := ok.waiting
  refine ⟨_,Finally.completes h out (pair := resolver (i+1)) cell waiting,
    ⟨?_,?_,⟨bound,?_,?_⟩,⟨held.above,held.created,held.after,held.issued,?_,?_⟩⟩,rfl⟩
  · simp [Finally.complete,resolver,Promises.State.record]
  · apply remaining.transfer
    intro j later _
    simp [Finally.complete,resolver,Promises.State.record,Promises.State.mark,
      Promises.State.putStatus,Nat.ne_of_gt later,promise_ne (Nat.ne_of_gt later)]
  · intro j later
    change s.next ≤ j at later
    simp [Finally.complete,resolver,Promises.State.record,Promises.State.mark,
      Promises.State.putStatus,promise_ne (show j ≠ i+1 by omega),free.promises j later]
  · intro j later
    change s.next ≤ j at later
    simp [Finally.complete,resolver,Promises.State.record,Promises.State.mark,
      Promises.State.putStatus,show j ≠ i+1 by omega,free.cells j later]
  · simp [Finally.complete,resolver,Promises.State.record,Promises.State.mark,
      Promises.State.putStatus,show o.cell ≠ i+1 by omega,held.cell]
  · simp [Finally.complete,resolver,Promises.State.record,Promises.State.mark,
      Promises.State.putStatus,promise_ne (show o.index ≠ i+1 by omega),held.promise]

theorem Frame.action (env : Effect.Store) (extra : List Job) (found : links[i]? = some l)
    (ok : Frame i (l :: tail) last input o s)
    (queued : s.jobs = .reaction (reaction i l) input.outcome :: extra) :
    ∃ t, one (host env links) s = some t ∧
      Frame (i+1) tail last (l.eval env input) o t ∧
      t.jobs = extra ++ jobs (i+1) (l.eval env input) last tail := by
  obtain ⟨ps,cs,jobs,clock⟩ := observe_fields i l input {s with jobs := extra}
  have before := (ok.withJobs extra).same ps cs clock
  obtain ⟨t,completed,after,order⟩ := before.completes (host env links) (l.eval env input)
  rw [jobs] at order
  refine ⟨t,?_,after,order⟩
  simp [one,Promises.step,queued,dispatch_input env found,completed]

private def finishCleanup (s : World) (v : Primitive.Value) (k : Nat) (fn : Ref)
    (input : PromiseChains.Result) (rs : List Reaction) : World :=
  Finally.complete (Finally.adoptPair s k) input rs
    {(Finally.third s v k fn input) with jobs := []}

private theorem last_step (v : Primitive.Value) (k : Nat) (fn : Ref)
    (input : PromiseChains.Result) (rs : List Reaction) (old : k < s.next)
    (waiting : s.promises (promise k) = some (.pending rs)) :
    one (carry input.outcome) (Finally.third s v k fn input) =
      some (finishCleanup s v k fn input rs) := by
  let w := {(Finally.third s v k fn input) with jobs := []}
  have unused : w.cells (Finally.adoptPair s k).cell =
      some ((Finally.adoptPair s k).promise, false) := by
    simp [w,Finally.third,Promises.State.record]
  have pending : w.promises (Finally.adoptPair s k).promise = some (.pending rs) := by
    simp [w,Finally.third,Finally.second,Finally.first,Finally.complete,Finally.invoked,
      Finally.prepared,Finally.wrapped,resolver,Finally.adoptPair,Promises.State.mark,
      Promises.State.record,Promises.State.putStatus,promise_ne (Nat.ne_of_lt old),
      promise_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt old)),waiting]
  have head : (Finally.third s v k fn input).jobs =
      [.reaction (.adopt (Finally.adoptPair s k)) input.outcome] := rfl
  have done := Finally.completes (carry input.outcome) input unused pending
  simp only [one,Promises.step,head,dispatch,Option.bind_eq_bind]
  rw [done]
  rfl

private theorem restored (v : Primitive.Value) (fn : Ref) (ok : Frame i (l :: tail) last input o s) :
    Frame (i+1) tail last input o (finishCleanup s v (i+1) fn input (watches (i+1) last tail)) := by
  have bound : i+1+tail.length < s.next := by
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using ok.space.above
  have outer : Reserved (i+1+tail.length) o s := by
    rw [show i+1+tail.length = i+(l :: tail).length by simp; omega]
    exact ok.outer
  have gt := outer.above
  have lt := outer.created
  have free := ok.space
  refine ⟨?_,?_,⟨show i+1+tail.length < s.next+3 by omega,?_,?_⟩,
    ⟨outer.above,show o.index < s.next+3 by omega,outer.after,
      show o.cell < s.next+3 by have := outer.issued; omega,?_,?_⟩⟩
  · simp [finishCleanup,Finally.complete,Finally.adoptPair,Promises.State.record]
  · apply ok.waiting.2.2.transfer
    intro j lower upper
    have before : j < s.next := by omega
    simp [finishCleanup,Finally.third,Finally.second,Finally.first,Finally.complete,Finally.invoked,
      Finally.prepared,Finally.wrapped,resolver,Finally.adoptPair,Promises.State.mark,
      Promises.State.record,Promises.State.putStatus,Nat.ne_of_lt before,
      Nat.ne_of_lt (Nat.lt_succ_of_lt before),show j ≠ s.next+2 by omega,
      promise_ne (Nat.ne_of_lt before),promise_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt before)),
      promise_ne (Nat.ne_of_gt lower),Nat.ne_of_gt lower]
  · intro j later
    change s.next+3 ≤ j at later
    simp [finishCleanup,Finally.third,Finally.second,Finally.first,Finally.complete,Finally.invoked,
      Finally.prepared,Finally.wrapped,resolver,Finally.adoptPair,Promises.State.mark,
      Promises.State.record,Promises.State.putStatus,promise_ne (show j ≠ i+1 by omega),
      promise_ne (show j ≠ s.next by omega),promise_ne (show j ≠ s.next+1 by omega),
      free.promises j (by omega)]
  · intro j later
    change s.next+3 ≤ j at later
    simp [finishCleanup,Finally.third,Finally.second,Finally.first,Finally.complete,Finally.invoked,
      Finally.prepared,Finally.wrapped,resolver,Finally.adoptPair,Promises.State.mark,
      Promises.State.record,Promises.State.putStatus,show j ≠ i+1 by omega,
      show j ≠ s.next by omega,show j ≠ s.next+1 by omega,show j ≠ s.next+2 by omega,
      free.cells j (by omega)]
  · have earlier := outer.issued
    have later := outer.after
    simp [finishCleanup,Finally.third,Finally.second,Finally.first,Finally.complete,Finally.invoked,
      Finally.prepared,Finally.wrapped,resolver,Finally.adoptPair,Promises.State.mark,
      Promises.State.record,Promises.State.putStatus,show o.cell ≠ i+1 by omega,
      show o.cell ≠ s.next by omega,show o.cell ≠ s.next+1 by omega,
      show o.cell ≠ s.next+2 by omega,outer.cell]
  · simp [finishCleanup,Finally.third,Finally.second,Finally.first,Finally.complete,Finally.invoked,
      Finally.prepared,Finally.wrapped,resolver,Finally.adoptPair,Promises.State.mark,
      Promises.State.record,Promises.State.putStatus,promise_ne (show o.index ≠ i+1 by omega),
      promise_ne (show o.index ≠ s.next by omega),promise_ne (show o.index ≠ s.next+1 by omega),
      outer.promise]

theorem Frame.cleanup {code : Cleanup}
    (ok : Frame i ((Stage.cleanup code).link :: tail) last input o s)
    (queued : s.jobs = jobs i input last ((Stage.cleanup code).link :: tail))
    (result : Except Int Primitive.Value) :
    ∃ turns, cleanupTurns s result = some turns ∧
      turns.previous.length = (match result with | .ok _ => 3 | .error _ => 0) ∧
      Frame (i+1) tail last (Cleanup.restore input result) o turns.last ∧
      turns.last.jobs = jobs (i+1) (Cleanup.restore input result) last tail := by
  have head : s.jobs = [.reaction (.handlers (resolver (i+1)) (some (onFulfilled i))
      (some (onRejected i))) input.outcome] := by
    simpa [jobs,watches,Stage.link,Link.ok,Link.err,reaction] using queued
  let fn := match input with
    | .success _ => onFulfilled i
    | .failure _ => onRejected i
  have select : Finally.chosen (some (onFulfilled i)) (some (onRejected i)) input.outcome =
      some fn := by cases input <;> rfl
  have old : i+1 < s.next := by
    have upper := ok.space.above
    simp only [List.length_cons] at upper
    omega
  obtain ⟨openPair,waiting,_⟩ := ok.waiting
  cases result with
  | error err =>
    let out := PromiseChains.Result.failure err
    let w := Finally.invoked s [] fn input.outcome
    have marked : Frame i ((Stage.cleanup code).link :: tail) last input o w :=
      ok.same rfl rfl rfl
    obtain ⟨t,done,next,order⟩ := marked.completes (carry out.outcome) out
    refine ⟨⟨[],t⟩,?_,rfl,next,order⟩
    simp only [cleanupTurns,head,Finally.handler _ head select]
    change forward (carry (.error (.thrown (.big err)))) (resolver (i+1))
      (.error (.thrown (.big err))) (Finally.invoked s [] fn input.outcome) = _ at done
    rw [done]
    rfl
  | ok v =>
    let a := Finally.first s v (i+1) fn input.outcome
    let b := Finally.second s v (i+1) fn input
    let c := Finally.third s v (i+1) fn input
    let d := finishCleanup s v (i+1) fn input (watches (i+1) last tail)
    refine ⟨⟨[a,b,c],d⟩,?_,rfl,restored v fn ok,rfl⟩
    simp only [cleanupTurns,head,Finally.wrap ok.space,Finally.prepare ok.space,
      Finally.first_step v old openPair head select,Finally.second_step s v (i+1) fn input old,
      Finally.third_step ok.space v (i+1) fn input old,last_step v (i+1) fn input _ old waiting,
      Option.bind_eq_bind,Option.bind_some]
    rfl

end
end ECMA.AsyncChains
