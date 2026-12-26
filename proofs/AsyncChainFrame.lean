import PromiseRead

/- A synchronous expression constructs one native Promise chain, with
   no user-visible access to the async function's own result promise.
   Reserve that promise at the next free chain address before dispatching
   any jobs. This allocation can be made after the pure seed and link
   installation because those expressions cannot inspect its identity.
   Every await and adoption registers on the actual terminal promise. -/
namespace ECMA.AsyncChains
open Objects Promises PromiseChains

structure Outer where
  index : Nat
  cell : Nat
  locked : Bool

def Outer.pair (o : Outer) : Resolver := ⟨promise o.index, o.cell⟩

def watches (i : Nat) (last : List Reaction) : List Link → List Reaction
  | [] => last
  | link :: _ => [reaction i link]

def jobs (i : Nat) (input : PromiseChains.Result) (last : List Reaction) (tail : List Link) :=
  (watches i last tail).map fun r => Job.reaction r input.outcome

def Waiting (last : List Reaction) : Nat → List Link → World → Prop
  | _, [], _ => True
  | i, _ :: tail, s =>
    s.cells (i+1) = some (promise (i+1),false) ∧
    s.promises (promise (i+1)) = some (.pending (watches (i+1) last tail)) ∧
    Waiting last (i+1) tail s

structure Reserved (n : Nat) (o : Outer) (s : World) : Prop where
  above : n < o.index
  created : o.index < s.next
  after : n < o.cell
  issued : o.cell < s.next
  cell : s.cells o.cell = some (promise o.index, o.locked)
  promise : s.promises (promise o.index) = some (.pending [])

structure Frame (i : Nat) (tail : List Link) (last : List Reaction)
    (input : PromiseChains.Result) (o : Outer) (s : World) : Prop where
  current : s.promises (promise i) = some (.settled input.outcome)
  waiting : Waiting last i tail s
  space : Space (i + tail.length) s
  outer : Reserved (i + tail.length) o s

section
variable {i : Nat} {input : PromiseChains.Result} {last : List Reaction} {o : Outer}
    {tail : List Link} {s t : World}

theorem Waiting.transfer (wait : Waiting last i tail s)
    (same : ∀ j, i < j → j ≤ i + tail.length →
      t.cells j = s.cells j ∧ t.promises (promise j) = s.promises (promise j)) :
    Waiting last i tail t := by
  induction tail generalizing i with
  | nil => trivial
  | cons l tail ih =>
    simp only [List.length_cons] at same
    have next := same (i+1) (by omega) (by omega)
    exact ⟨next.1.trans wait.1, next.2.trans wait.2.1,
      ih wait.2.2 (fun j lt le => same j (by omega) (by omega))⟩

theorem Waiting.of_pending (p : Pending i tail s) : Waiting [] i tail s := by
  induction tail generalizing i with
  | nil => trivial
  | cons l tail ih =>
    exact ⟨p.1,by cases tail <;> exact p.2.1,ih p.2.2⟩

theorem Waiting.terminal {link : Link} (p : Waiting last i (link :: tail) s) :
    s.promises (promise (i+1+tail.length)) = some (.pending last) := by
  induction tail generalizing i link with
  | nil => exact p.2.1
  | cons l tail ih =>
    rw [List.length_cons, show i + 1 + (tail.length + 1) = i + 1 + 1 + tail.length by omega]
    exact ih p.2.2

theorem Waiting.attach (wait : Waiting [] i tail s) (r : Reaction) :
    Waiting [r] i tail (s.putStatus (promise (i+tail.length)) (.pending [r])) := by
  induction tail generalizing i with
  | nil => trivial
  | cons l tail ih =>
    rw [List.length_cons, show i + (tail.length + 1) = i + 1 + tail.length by omega]
    refine ⟨wait.1,?_,ih wait.2.2⟩
    cases tail with
    | nil => exact Promises.State.putStatus_here _ _ _
    | cons link tail =>
      have ne : promise (i+1) ≠ promise (i+1+(link :: tail).length) :=
        promise_ne (by simp)
      rw [Promises.State.putStatus]
      simp only [ne,↓reduceIte]
      exact wait.2.1

theorem Frame.native (ok : Frame i tail last input o s) :
    (s.promises (promise (i+tail.length))).isSome := by
  cases tail with
  | nil => simp [ok.current]
  | cons link tail =>
    rw [List.length_cons, show i + (tail.length + 1) = i + 1 + tail.length by omega,
      ok.waiting.terminal]
    rfl

theorem Frame.withJobs (ok : Frame i tail last input o s) (queue : List Job) :
    Frame i tail last input o {s with jobs := queue} :=
  ⟨ok.current, ok.waiting.transfer (fun _ _ _ => ⟨rfl,rfl⟩),
    ⟨ok.space.above,ok.space.promises,ok.space.cells⟩,
    ⟨ok.outer.above,ok.outer.created,ok.outer.after,ok.outer.issued,ok.outer.cell,ok.outer.promise⟩⟩

theorem Frame.attach (ok : Frame i tail [] input o s)
    (queued : s.jobs = jobs i input [] tail) (r : Reaction) :
    ∃ t, register (promise (i+tail.length)) r s = some t ∧
      Frame i tail [r] input o t ∧ t.jobs = jobs i input [r] tail := by
  cases tail with
  | nil =>
    have queuedFrame : Frame i [] [r] input o s := ⟨ok.current,trivial,ok.space,ok.outer⟩
    refine ⟨_, register_settled r ok.current, queuedFrame.withJobs _,?_⟩
    simp [queued,jobs,watches]
  | cons link tail =>
    let n := i + (link :: tail).length
    have last : s.promises (promise n) = some (.pending []) := by
      simpa [n,Nat.add_assoc,Nat.add_comm 1] using ok.waiting.terminal
    have before : i < n := by simp [n]
    have free := ok.space
    have outer := ok.outer
    have below : n < s.next := free.above
    have later : n < o.index := outer.above
    refine ⟨s.putStatus (promise n) (.pending [r]), by change register (promise n) _ _ = _; simp [register,last],
      ⟨?_,ok.waiting.attach r,⟨free.above,?_,free.cells⟩,⟨outer.above,outer.created,outer.after,
        outer.issued,outer.cell,?_⟩⟩,queued⟩
    · simp [Promises.State.putStatus,promise_ne (Nat.ne_of_lt before),ok.current]
    · intro j ge
      change s.next ≤ j at ge
      simp [Promises.State.putStatus,promise_ne (show j ≠ n by omega),free.promises j ge]
    · simp [Promises.State.putStatus,promise_ne (Nat.ne_of_gt later),outer.promise]

def outer (s : World) : Outer := ⟨s.next,s.next,false⟩
def allocated (s : World) : World :=
  {(s.putStatus (promise s.next) (.pending [])).mark (resolver s.next) false with next := s.next+1}

theorem allocate {tail : List Link} (ready : Ready 0 input tail s) :
    create (promise s.next) s = some ((outer s).pair,allocated s) ∧
      Frame 0 tail [] input (outer s) (allocated s) ∧
      (allocated s).jobs = jobs 0 input [] tail := by
  have free := ready.space
  have bound := free.above
  have gt : 0 < s.next := by omega
  refine ⟨?_,⟨?_,?_,⟨Nat.lt_succ_of_lt bound,?_,?_⟩,
    ⟨bound,Nat.lt_succ_self _,bound,Nat.lt_succ_self _,?_,?_⟩⟩,?_⟩
  · simp [create,issue,allocated,outer,Outer.pair,resolver,Promises.State.putStatus,_root_.guard,
      free.promises _ .refl,free.cells _ .refl]
  · simp [allocated,Promises.State.mark,Promises.State.putStatus,promise_ne (Nat.ne_of_lt gt),
      ready.current]
  · apply (Waiting.of_pending ready.pending).transfer
    intro j _ le
    have lt : j < s.next := Nat.lt_of_le_of_lt le bound
    simp [allocated,Promises.State.putStatus,Promises.State.mark,resolver,Nat.ne_of_lt lt,
      promise_ne (Nat.ne_of_lt lt)]
  · intro j later
    change s.next + 1 ≤ j at later
    simp [allocated,Promises.State.mark,Promises.State.putStatus,
      promise_ne (show j ≠ s.next by omega),free.promises j (by omega)]
  · intro j later
    change s.next + 1 ≤ j at later
    simp [allocated,Promises.State.mark,Promises.State.putStatus,resolver,
      show j ≠ s.next by omega,free.cells j (by omega)]
  · simp [allocated,outer,resolver,Promises.State.mark]
  · simp [allocated,outer,Promises.State.mark]
  · cases tail <;> exact ready.queue

end
end ECMA.AsyncChains
