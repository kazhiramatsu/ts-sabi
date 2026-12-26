import ObjectStaticSpec
import ObjectLaws

/- An adaptive client selects its next bigint argument based on the
   last returned value. Only the verifier sees private observations.
   The module is initialized once, before even the first request. -/
namespace ECMA.Objects.Statics

inductive Client where
  | stop
  | send (input : Int) (resume : Int → Client)

def Client.fixed : List Int → Client
  | [] => .stop
  | i :: rest => .send i fun _ => fixed rest

structure Trace where
  final : Int
  replies : List Observation
  log : List Event

def Client.predict (p : Program) (v : Int) : Client → Trace
  | .stop => ⟨v, [], []⟩
  | .send input resume =>
    let o := p.observe v input
    let tail := predict p o.after (resume o.result)
    ⟨tail.final, o :: tail.replies, events o.input o.after ++ tail.log⟩

def Program.logged (p : Program) (initial : Heap) (input : Int) : Action Observation :=
  fun s => do
    let out ← p.invoke input s
    match out.result with
    | .error err => return ⟨out.heap, .error err, out.events⟩
    | .ok _ => return ⟨out.heap, .ok (← extract initial s input out), out.events⟩

def Client.loop (p : Program) (initial : Heap) : Client → Action (List Observation)
  | .stop => ret []
  | .send input resume => do
    let o ← p.logged initial input
    let rest ← loop p initial (resume o.result)
    ret (o :: rest)

def Client.run (p : Program) (c : Client) : Action (List Observation) := do
  p.initialize
  let initial ← current
  c.loop p initial

def Client.trace (p : Program) (c : Client) := c.predict p p.initial

def Client.outcome (p : Program) (s : Heap) (c : Client) : Finish (List Observation) :=
  let trace := c.trace p
  ⟨p.state s trace.final, .ok trace.replies, p.initEvents ++ trace.log⟩

theorem Program.logged_call (p : Program) (s : Heap) (before input : Int) :
    p.logged (p.state s p.initial) input (p.state s before) =
      some ⟨p.state s (p.after before input), .ok (p.observe before input),
        events input (p.after before input)⟩ := by
  simp only [logged, p.invoked, Option.bind_eq_bind, Option.bind_some]
  change (do
      let o ← extract (p.state s p.initial) (p.state s before) input (p.outcome s before input)
      pure (Finish.mk (p.state s (p.after before input)) (.ok o)
        (events input (p.after before input))) : Option (Finish Observation)) = _
  rw [p.extracted]
  rfl

theorem Client.loop_correct (p : Program) (s : Heap) (v : Int) (c : Client) :
    c.loop p (p.state s p.initial) (p.state s v) =
      some ⟨p.state s (c.predict p v).final, .ok (c.predict p v).replies,
        (c.predict p v).log⟩ := by
  induction c generalizing v with
  | stop => rfl
  | send input resume ih =>
    let o := p.observe v input
    let tail := (resume o.result).predict p o.after
    have append : (do
        let rest ← (resume o.result).loop p (p.state s p.initial)
        ret (o :: rest)) (p.state s o.after) =
        some ⟨p.state s tail.final, .ok (o :: tail.replies), tail.log⟩ := by
      have both := bind_ok (next := fun rest => ret (o :: rest)) (ys := [])
        (u := p.state s tail.final) (r := .ok (o :: tail.replies))
        (ih o.result o.after) rfl
      rw [List.append_nil] at both
      exact both
    rw [loop, predict]
    apply bind_ok (ys := tail.log) (p.logged_call s v input)
    exact append

theorem Client.executed (p : Program) (s : Heap) (c : Client) :
    c.run p s = some (c.outcome p s) := by
  unfold run outcome
  apply bind_ok (ys := (c.trace p).log) (p.initialization s)
  rw [current_bind]
  exact c.loop_correct p s p.initial

theorem Client.satisfies {f : File} (verified : f.verify = true) (v : Int) (c : Client) :
    ∀ o ∈ (c.predict f.program v).replies, f.holds o = true := by
  induction c generalizing v with
  | stop => simp [predict]
  | send input resume ih =>
    intro o member
    simp only [predict, List.mem_cons] at member
    rcases member with rfl | rest
    · exact f.verify_iff.mp verified v input
    · exact ih _ _ o rest

-- Every candidate violation is observable in a real two-call history.
def Program.replay (p : Program) (before input : Int) :=
  Client.fixed [p.seed before, input]

theorem Program.replayed (p : Program) (before input : Int) :
    ((p.replay before input).trace p).replies =
      [p.observe p.initial (p.seed before), p.observe before input] := by
  simp only [replay, Client.trace, Client.fixed, Client.predict, observe, p.reaches]

theorem File.history_iff (f : File) :
    f.verify = true ↔ ∀ c : Client, ∀ o ∈ (c.trace f.program).replies, f.holds o = true := by
  constructor
  · exact fun ok c => c.satisfies ok f.program.initial
  · intro all
    apply f.verify_iff.mpr
    intro before input
    apply all (f.program.replay before input)
    rw [f.program.replayed]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

end ECMA.Objects.Statics
