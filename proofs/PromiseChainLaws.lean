import PromiseChain

namespace ECMA.PromiseChains
open Objects Promises

abbrev World := Promises.State

-- Keep symbolic inputs in conditional form until a branch is selected.
-- This also avoids evaluating the inactive handler during simplification.
theorem Link.eval_success (env : Effect.Store) (n : Int) (link : Link) :
    link.eval env (.success n) = match link.ok with
      | none => .success n
      | some f => f.apply env n := by rfl

theorem Link.eval_failure (env : Effect.Store) (n : Int) (link : Link) :
    link.eval env (.failure n) = match link.err with
      | none => .failure n
      | some f => f.apply env n := by rfl

theorem Link.eval_branch (env : Effect.Store) (c : Prop) [Decidable c] (a b : Result) (l : Link) :
    l.eval env (if c then a else b) = if c then l.eval env a else l.eval env b := by
  split <;> rfl

section
variable {env : Effect.Store} {links : List Link} {l : Link} {i : Nat}

theorem callback_ok (indexed : links[i]? = some l) : callback links (onFulfilled i) = l.ok := by
  have index : (onFulfilled i - 2) / 3 = i := by change (3*i+2-2)/3 = i; omega
  simp [callback, index, indexed]

theorem callback_err (indexed : links[i]? = some l) : callback links (onRejected i) = l.err := by
  have index : (onRejected i - 2) / 3 = i := by change (3*i+3-2)/3 = i; omega
  have ne : onRejected i ≠ onFulfilled i := by change 3*i + 3 ≠ 3*i + 2; omega
  simp [callback, index, indexed, ne]

def reaction (i : Nat) (link : Link) : Reaction :=
  .handlers (resolver (i+1)) (if link.ok.isSome then some (onFulfilled i) else none)
    (if link.err.isSome then some (onRejected i) else none)

private theorem callable_ok (env : Effect.Store) (links : List Link) (i : Nat) (f : Option Callback) :
    (host env links).function? (method (onFulfilled i) f) =
      if f.isSome then some (onFulfilled i) else none := by
  have positive : 0 < onFulfilled i := by change 0 < 3*i+2; omega
  have legal : onFulfilled i % 3 ≠ 1 := by change (3*i+2)%3 ≠ 1; omega
  cases f <;> simp [Host.function?, method, host, positive, legal, Val.undef]

private theorem callable_err (env : Effect.Store) (links : List Link) (i : Nat) (f : Option Callback) :
    (host env links).function? (method (onRejected i) f) =
      if f.isSome then some (onRejected i) else none := by
  have positive : 0 < onRejected i := by change 0 < 3*i+3; omega
  have legal : onRejected i % 3 ≠ 1 := by change (3*i+3)%3 ≠ 1; omega
  cases f <;> simp [Host.function?, method, host, positive, legal, Val.undef]

end

theorem promise_ne {i j : Nat} (ne : i ≠ j) : promise i ≠ promise j := by
  change 3*i + 1 ≠ 3*j + 1
  omega

-- Installation starts at a settled seed. All subsequent receivers are
-- still pending. The host must see exactly one initial job if the chain
-- has at least one link.
def front (i : Nat) : List Link → List Reaction
  | [] => []
  | l :: _ => [reaction i l]

def frontStatus (i : Nat) (links : List Link) : Option Result → Status
  | none => .pending (front i links)
  | some input => .settled input.outcome

def enqueued (i : Nat) (links : List Link) : Option Result → List Job
  | none => []
  | some input => (front i links).map fun r => .reaction r input.outcome

def Pending : Nat → List Link → World → Prop
  | _, [], _ => True
  | i, _ :: tail, s =>
    s.cells (i+1) = some (promise (i+1), false) ∧
    s.promises (promise (i+1)) = some (.pending (front (i+1) tail)) ∧
    Pending (i+1) tail s

private structure Fresh (i : Nat) (source : Option Result) (s : World) : Prop where
  current : s.promises (promise i) = some (frontStatus i [] source)
  next : s.next = i+1
  refs : ∀ j, i < j → s.promises (promise j) = none
  cells : ∀ j, i < j → s.cells j = none

private def allocated (i : Nat) (s : World) : World :=
  { (s.putStatus (promise (i+1)) (.pending [])).mark (resolver (i+1)) false with next := i+2 }

private def attached (i : Nat) (source : Option Result) (l : Link) (s : World) : World :=
  match source with
  | none => (allocated i s).putStatus (promise i) (.pending [reaction i l])
  | some input =>
    {allocated i s with jobs := s.jobs ++ [.reaction (reaction i l) input.outcome]}

private structure Earlier (i : Nat) (s t : World) : Prop where
  promises : ∀ j, j < i → t.promises (promise j) = s.promises (promise j)
  cells : ∀ j, j ≤ i → t.cells j = s.cells j

-- Internal promises created by finally use slots after all source links.
structure Space (last : Nat) (s : World) : Prop where
  above : last < s.next
  promises : ∀ j, s.next ≤ j → s.promises (promise j) = none
  cells : ∀ j, s.next ≤ j → s.cells j = none

section
variable {env : Effect.Store} {links : List Link} {i : Nat} {source : Option Result}
  {s : World}

private theorem chain_one (env : Effect.Store) (links : List Link) (l : Link)
    (ready : Fresh i source s) :
    chain (host env links) (promise i) (promise (i+1))
      (method (onFulfilled i) l.ok) (method (onRejected i) l.err) s = some (attached i source l s) := by
  have made : create (promise (i+1)) s = some (resolver (i+1), allocated i s) := by
    simp [create, issue, ready.next, ready.refs _ (Nat.lt_succ_self i), allocated,
      Promises.State.putStatus, ready.cells _ (Nat.lt_succ_self i), resolver, _root_.guard]
  have current : (allocated i s).promises (promise i) = some (frontStatus i [] source) := by
    simp [allocated, Promises.State.mark, Promises.State.putStatus,
      promise_ne (Nat.ne_of_lt (Nat.lt_succ_self i)), ready.current]
  simp only [chain, callable_ok, callable_err, made, Option.bind_eq_bind, Option.bind_some]
  cases source with
  | none => simp [attached, register, current, frontStatus, front, reaction]
  | some input =>
    exact register_settled (reaction i l) (out := input.outcome) current

private theorem next_fresh (l : Link) (ready : Fresh i source s) :
    Fresh (i+1) none (attached i source l s) := by
  have diff := promise_ne (Nat.ne_of_gt (Nat.lt_succ_self i))
  constructor
  · cases source <;> simp [attached, allocated, frontStatus, front, Promises.State.putStatus,
      Promises.State.mark, diff]
  · cases source <;> rfl
  · intro j lt
    have prev : i < j := by omega
    cases source <;> simp [attached, allocated, Promises.State.putStatus, Promises.State.mark,
      promise_ne (Nat.ne_of_gt lt), promise_ne (Nat.ne_of_gt prev), ready.refs j prev]
  · intro j lt
    have prev : i < j := by omega
    cases source <;> simp [attached, allocated, Promises.State.putStatus, Promises.State.mark,
      resolver, Nat.ne_of_gt lt, ready.cells j prev]

private theorem unchanged (i : Nat) (s : World) (source : Option Result) (l : Link) :
    Earlier i s (attached i source l s) := by
  constructor
  · intro j lt
    have prev : j < i+1 := by omega
    cases source <;> simp [attached, allocated, Promises.State.putStatus, Promises.State.mark,
      promise_ne (Nat.ne_of_lt lt), promise_ne (Nat.ne_of_lt prev)]
  · intro j le
    have diff : j ≠ i+1 := by omega
    cases source <;> simp [attached, allocated, Promises.State.putStatus, Promises.State.mark,
      resolver, diff]

private theorem install_ready (env : Effect.Store) (links tail : List Link) (ready : Fresh i source s) :
    ∃ t, install (host env links) i tail s = some t ∧ Earlier i s t ∧
      t.promises (promise i) = some (frontStatus i tail source) ∧
      t.jobs = s.jobs ++ enqueued i tail source ∧ Pending i tail t ∧
      Space (i + tail.length) t := by
  induction tail generalizing i source s with
  | nil =>
    refine ⟨s, rfl, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ready.current, ?_, trivial, ?_⟩
    · cases source <;> simp [enqueued, front]
    · rw [List.length_nil, Nat.add_zero]
      exact ⟨by rw [ready.next]; exact Nat.lt_succ_self _,
        fun j lt => ready.refs j (by rw [ready.next] at lt; exact lt), fun j lt => ready.cells j (by rw [ready.next] at lt; exact lt)⟩
  | cons l tail ih =>
    obtain ⟨last, installed, earlier, status, jobs, pending, free⟩ := ih (next_fresh l ready)
    have same := unchanged i s source l
    refine ⟨last, by simp [install, chain_one env links l ready, installed],
      ⟨fun j lt => (earlier.promises j (by omega)).trans (same.promises j lt),
       fun j le => (earlier.cells j (by omega)).trans (same.cells j le)⟩, ?_, ?_,
       ⟨?_, status, pending⟩, ?_⟩
    · rw [earlier.promises i (Nat.lt_succ_self i)]
      cases source <;> simp [attached, allocated, Promises.State.putStatus, Promises.State.mark,
        frontStatus, front, promise_ne (Nat.ne_of_lt (Nat.lt_succ_self i)), ready.current]
    · rw [jobs]
      cases source <;> simp [enqueued, attached, allocated, front, Promises.State.putStatus,
        Promises.State.mark]
    · rw [earlier.cells (i+1) .refl]
      cases source <;> simp [attached, allocated, Promises.State.putStatus, Promises.State.mark, resolver]
    · rw [List.length_cons, show i + (tail.length + 1) = i + 1 + tail.length by omega]
      exact free
end

structure Ready (i : Nat) (input : Result) (tail : List Link) (s : World) : Prop where
  current : s.promises (promise i) = some (.settled input.outcome)
  queue : s.jobs = enqueued i tail (some input)
  pending : Pending i tail s
  space : Space (i + tail.length) s

private def initial (input : Result) : World :=
  { promises := fun p => if p = promise 0 then some (.settled input.outcome) else none
    cells := fun k => if k = 0 then some (promise 0, true) else none
    next := 1
    events := [.settle (promise 0) input.outcome] }

private theorem seed_ok (h : Host) (input : Result) : seed h input = some (initial input) := by
  cases input <;> simp [seed, promiseResolve, create, issue, Promises.resolve, reject, claim, resolveValue,
    settle, Promises.State.putStatus, Promises.State.mark, Promises.State.record, initial,
    Result.outcome, Val.big, _root_.guard]
  all_goals constructor <;> funext x <;> split <;> simp_all

private theorem fresh_seed (input : Result) : Fresh 0 (some input) (initial input) := by
  constructor
  · simp [initial, frontStatus]
  · rfl
  · intro j lt
    simp [initial, promise_ne (Nat.ne_of_gt lt)]
  · intro j lt
    simp [initial, Nat.ne_of_gt lt]

theorem installed (env : Effect.Store) (input : Result) (links : List Link) :
    ∃ s, start env input links = some s ∧ Ready 0 input links s := by
  obtain ⟨s, prepared, _, current, jobs, pending, free⟩ :=
    install_ready env links links (fresh_seed input)
  exact ⟨s, by simp [start, seed_ok, prepared], current, jobs, pending, free⟩

-- The handler invocation itself leaves the object heap unchanged.
-- The promise runtime records its function identity and actual argument.
def observe (i : Nat) (l : Link) (input : Result) (s : World) : World :=
  match input with
  | .success _ => if l.ok.isSome then s.record (.handler (onFulfilled i) input.outcome) else s
  | .failure _ => if l.err.isSome then s.record (.handler (onRejected i) input.outcome) else s

theorem observe_fields (i : Nat) (l : Link) (input : Result) (s : World) :
    (observe i l input s).promises = s.promises ∧
    (observe i l input s).cells = s.cells ∧ (observe i l input s).jobs = s.jobs ∧
    (observe i l input s).next = s.next := by
  cases input <;> simp only [observe] <;> split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem dispatch_input (env : Effect.Store) {links : List Link} {i : Nat} {l : Link}
    (found : links[i]? = some l) (input : Result) (s : World) :
    dispatch (host env links) (.reaction (reaction i l) input.outcome) s =
      (do
        let t ← forward (host env links) (resolver (i+1)) (l.eval env input).outcome
          (observe i l input s)
        return (t, none)) := by
  cases input with
  | success n =>
    cases present : l.ok <;>
      simp [dispatch, reaction, runHandler, Result.outcome, Link.eval, present, observe, host,
        invoke, Val.big, callback_ok found, Result.argument, Promises.State.objects, Promises.State.record]
  | failure n =>
    cases present : l.err <;>
      simp [dispatch, reaction, runHandler, Result.outcome, Link.eval, present, observe, host,
        invoke, Val.big, callback_err found, Result.argument, Promises.State.objects, Promises.State.record]

def resolved (i : Nat) (out : Result) (tail : List Link) (s : World) : World :=
  let locked := s.mark (resolver i) true
  let done := locked.putStatus (promise i) (.settled out.outcome)
  {done.record (.settle (promise i) out.outcome) with jobs := enqueued i tail (some out)}

theorem resolve_next (h : Host) (i : Nat) (out : Result) (tail : List Link) (s : World)
    (unused : s.cells i = some (promise i, false))
    (waiting : s.promises (promise i) = some (.pending (front i tail))) (idle : s.jobs = []) :
    forward h (resolver i) out.outcome s = some (resolved i out tail s) := by
  have first : forward h (resolver i) out.outcome s =
      settle (promise i) out.outcome (s.mark (resolver i) true) := by
    cases out <;> exact claim_open _ (pair := resolver i) unused
  have current : (s.mark (resolver i) true).promises (promise i) = some (.pending (front i tail)) :=
    waiting
  rw [first, settle_fifo _ current]
  simp [resolved, enqueued, Promises.State.mark, idle]

theorem pending_transfer {i : Nat} {tail : List Link} {s t : World}
    (pending : Pending i tail s)
    (unchanged : ∀ j, i < j → t.cells j = s.cells j ∧ t.promises (promise j) = s.promises (promise j)) :
    Pending i tail t := by
  induction tail generalizing i with
  | nil => trivial
  | cons l tail ih =>
    obtain ⟨cell, status, rest⟩ := pending
    have next := unchanged (i+1) (Nat.lt_succ_self i)
    exact ⟨next.1.trans cell, next.2.trans status, ih rest
      (fun j lt => unchanged j (Nat.lt_trans (Nat.lt_succ_self i) lt))⟩

theorem step_ready (env : Effect.Store) {links tail : List Link} {i : Nat} {input : Result}
    {l : Link} {s : World} (found : links[i]? = some l) (ready : Ready i input (l :: tail) s) :
    ∃ t, Promises.step (host env links) s = some (t, none) ∧
      Ready (i+1) (l.eval env input) tail t := by
  let seen := observe i l input {s with jobs := []}
  obtain ⟨refs, cells, idle, clock⟩ := observe_fields i l input {s with jobs := []}
  obtain ⟨cell, status, rest⟩ := ready.pending
  have marked := resolve_next (host env links) (i+1) (l.eval env input) tail seen
    ((congrFun cells (i+1)).trans cell) ((congrFun refs _).trans status) idle
  refine ⟨resolved (i+1) (l.eval env input) tail seen, ?_, ?_, rfl, ?_, ?_⟩
  · have head : s.jobs = [.reaction (reaction i l) input.outcome] := ready.queue
    simp only [Promises.step, head, dispatch_input env found, marked, seen,
      Option.bind_eq_bind, Option.bind_some]
    rfl
  · simp [resolved, Promises.State.record]
  · apply pending_transfer rest
    intro j gt
    simp [resolved, Promises.State.record, Promises.State.putStatus, Promises.State.mark,
      resolver, Nat.ne_of_gt gt, promise_ne (Nat.ne_of_gt gt), seen, refs, cells]
  · have free := ready.space
    have above : i + 1 + tail.length < s.next := by
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using free.above
    have time : seen.next = s.next := clock
    refine ⟨show i + 1 + tail.length < seen.next by rw [time]; exact above, ?_, ?_⟩
    · intro j bound
      change seen.next ≤ j at bound
      rw [time] at bound
      have diff : j ≠ i + 1 := by omega
      simp [resolved, Promises.State.record, Promises.State.putStatus, Promises.State.mark,
        promise_ne diff, seen, refs, free.promises j bound]
    · intro j bound
      change seen.next ≤ j at bound
      rw [time] at bound
      have diff : j ≠ i + 1 := by omega
      simp [resolved, Promises.State.record, Promises.State.putStatus, Promises.State.mark,
        resolver, diff, seen, cells, free.cells j bound]

theorem finish_chain (env : Effect.Store) {links tail : List Link} {i : Nat} {input : Result}
    {s : World} (indexed : ∀ j, tail[j]? = links[i+j]?) (ready : Ready i input tail s) :
    ∃ t, advance (host env links) tail.length s = some t ∧
      t.promises (promise (i + tail.length)) = some (.settled (evaluate env input tail).outcome) ∧
      t.jobs = [] := by
  induction tail generalizing i input s with
  | nil => exact ⟨s, rfl, ready.current, ready.queue⟩
  | cons l tail ih =>
    have found : links[i]? = some l := by simpa using (indexed 0).symm
    obtain ⟨next, stepped, later⟩ := step_ready env found ready
    have aligned : ∀ j, tail[j]? = links[i+1+j]? := by
      intro j
      rw [show i + 1 + j = i + (j + 1) by omega]
      simpa using indexed (j+1)
    obtain ⟨last, advanced, status, idle⟩ := ih aligned later
    refine ⟨last, by simp [advance, stepped, advanced], ?_, idle⟩
    rw [List.length_cons, show i + (tail.length + 1) = i + 1 + tail.length by omega, evaluate]
    exact status

theorem total (env : Effect.Store) (input : Result) (links : List Link) :
    ∃ t, run env input links = some t ∧
      t.promises (promise links.length) = some (.settled (evaluate env input links).outcome) ∧
      t.jobs = [] := by
  obtain ⟨s, entered, ready⟩ := installed env input links
  obtain ⟨t, advanced, status, idle⟩ :=
    finish_chain env (links := links) (fun j => by simp) ready
  exact ⟨t, by simp [run, entered, advanced], by simpa using status, idle⟩

end ECMA.PromiseChains
