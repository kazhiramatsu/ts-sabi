import AsyncChainFrame

/- A bare return forwards a promise reference, locking the first pair.
   Calling its native then method is a separate FIFO job. A new resolving
   pair for the same outer promise observes the chain at dispatch time. -/
namespace ECMA.AsyncChains
open Objects Promises PromiseChains

def adoptJob (h : Host) (o : Outer) (n : Nat) :=
  Job.thenable (promise o.index) (promise n) h.promiseThen

def reissued (h : Host) (o : Outer) (n : Nat) (s : World) : World :=
  let pair : Resolver := ⟨promise o.index,s.next⟩
  let issued := {s.mark pair false with next := s.next+1}
  issued.record (.callThen (promise n) h.promiseThen pair)

section
variable {i : Nat} {input : PromiseChains.Result} {o : Outer}
    {tail : List Link} {s : World}

theorem Frame.lock (h : Host) (ready : Frame i tail [] input o s) (openCell : o.locked = false)
    (queued : s.jobs = jobs i input [] tail) :
    ∃ t, Promises.resolve h o.pair (.ref (promise (i+tail.length))) s = some t ∧
      Frame i tail [] input {o with locked := true} t ∧
      t.jobs = jobs i input [] tail ++ [adoptJob h o (i+tail.length)] := by
  have outer := ready.outer
  have free := ready.space
  have old := outer.after
  have used := outer.issued
  have unused : s.cells o.pair.cell = some (o.pair.promise,false) := openCell ▸ outer.cell
  have diff : promise (i+tail.length) ≠ o.pair.promise :=
    promise_ne (Nat.ne_of_lt outer.above)
  refine ⟨_, native_adoption h unused diff ready.native,
    ⟨ready.current,?_,⟨free.above,free.promises,?_⟩,
      ⟨outer.above,outer.created,outer.after,outer.issued,?_,outer.promise⟩⟩,?_⟩
  · apply ready.waiting.transfer
    intro j _ le
    simp [Promises.State.record,Promises.State.mark,Outer.pair,show j ≠ o.cell by omega]
  · intro j ge
    change s.next ≤ j at ge
    simp [Promises.State.record,Promises.State.mark,Outer.pair,
      show j ≠ o.cell by omega,free.cells j ge]
  · simp [Promises.State.record,Promises.State.mark,Outer.pair]
  · simp only [queued,adoptJob,Outer.pair]

theorem Frame.reissue (h : Host) (ready : Frame i tail [] input o s) :
    Frame i tail [] input ⟨o.index,s.next,false⟩ (reissued h o (i+tail.length) s) := by
  have free := ready.space
  have outer := ready.outer
  have bound := free.above
  refine ⟨ready.current,?_,⟨Nat.lt_succ_of_lt bound,?_,?_⟩,
    ⟨outer.above,Nat.lt_succ_of_lt outer.created,bound,Nat.lt_succ_self _,?_,outer.promise⟩⟩
  · apply ready.waiting.transfer
    intro j _ le
    simp [reissued,Promises.State.record,Promises.State.mark,show j ≠ s.next by omega]
  · intro j ge
    change s.next+1 ≤ j at ge
    exact free.promises _ (by omega)
  · intro j ge
    change s.next+1 ≤ j at ge
    simp [reissued,Promises.State.record,Promises.State.mark,
      show j ≠ s.next by omega,free.cells j (by omega)]
  · simp [reissued,Promises.State.record,Promises.State.mark]

theorem Frame.adopt (h : Host) (ready : Frame i tail [] input o s)
    (queued : s.jobs = adoptJob h o (i+tail.length) :: jobs i input [] tail) :
    ∃ t, Promises.step h s = some (t,none) ∧
      Frame i tail [.adopt ⟨promise o.index,s.next⟩] input ⟨o.index,s.next,false⟩ t ∧
      t.jobs = jobs i input [.adopt ⟨promise o.index,s.next⟩] tail := by
  let clean := {s with jobs := jobs i input [] tail}
  let pair : Resolver := ⟨promise o.index,s.next⟩
  let issued := {clean.mark pair false with next := s.next+1}
  have done : issue (promise o.index) clean = some (pair,issued) := by
    simp only [issue, clean, ready.space.cells _ .refl, Option.isNone_none, _root_.guard,↓reduceIte]
    rfl
  have current := (ready.withJobs (jobs i input [] tail)).reissue h
  obtain ⟨t,attached,next,queue⟩ := current.attach rfl (.adopt pair)
  refine ⟨t,?_,next,queue⟩
  have called : runThenable h (promise o.index) (promise (i+tail.length)) h.promiseThen clean =
      some t := by
    have valid : ((reissued h o (i+tail.length) clean).promises (promise (i+tail.length))).isNone =
        false := by
      obtain ⟨st,hit⟩ := Option.isSome_iff_exists.mp current.native
      change (reissued h o (i+tail.length) clean).promises _ = some st at hit
      rw [hit]
      rfl
    simp only [runThenable, done, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
    change (do
      if ((reissued h o (i+tail.length) clean).promises (promise (i+tail.length))).isNone then
        return ← reject pair (.error .typeError) (reissued h o (i+tail.length) clean)
      return ← register (promise (i+tail.length)) (.adopt pair) (reissued h o (i+tail.length) clean)) = _
    simp only [valid,Bool.false_eq_true,↓reduceIte]
    exact attached
  simp only [Promises.step,queued,adoptJob,dispatch]
  change (do return (← runThenable h (promise o.index) (promise (i+tail.length)) h.promiseThen clean,none)) = _
  rw [called]
  rfl

end
end ECMA.AsyncChains
