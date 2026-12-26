import AsyncGeneratorSafety

/- Progress for closed generators. All inputs, explicit awaits and
   implicit awaits here operate on ECMAScript primitives. This leaves
   no unresolved external thenables. The host starts with a disjoint
   supply for promises, iterator results and private resume tags. -/
namespace ECMA.AsyncGenerators
open Objects
open Generators (Request Reply Exit)
open Promises (Outcome)

inductive BasicRequest : Request → Prop where
  | next : BasicRequest (.next (.prim v))
  | ret : BasicRequest (.return (.prim v))
  | raise : BasicRequest (.throw (.prim v))

inductive BasicInput : Input → Prop where
  | next : BasicInput (.next (.prim v))
  | ret : BasicInput (.returned (.prim v))
  | raise : BasicInput (.raised (.thrown (.prim v)))

inductive ClosedBody : Body → Prop where
  | finish : ClosedBody (.finish e)
  | pause (all : ∀ input, BasicInput input → ClosedBody (k input)) : ClosedBody (.pause v k)
  | wait (next : ClosedBody (k (.ok (.prim v)))) : ClosedBody (.wait (.prim v) k)

namespace ClosedBody

theorem bindExit {b : Body} (body : ClosedBody b) {k : Exit → Body}
    (all : ∀ e, ClosedBody (k e)) : ClosedBody (b.bindExit k) := by
  induction body with
  | finish => exact all _
  | pause _ ih => exact .pause ih
  | wait _ ih => exact .wait ih

theorem ret (v : Primitive.Value) : ClosedBody (.ret (.prim v)) := .wait .finish

theorem yield (v : Primitive.Value) {k : Val → Body}
    (all : ∀ a, ClosedBody (k (.prim a))) : ClosedBody (.yield (.prim v) k) := by
  refine .wait (.pause ?_)
  intro i basic
  cases basic with
  | next => exact all _
  | ret | raise => exact .finish

theorem tryFinally {b cleanup : Body} (main : ClosedBody b) (clean : ClosedBody cleanup) :
    ClosedBody (b.tryFinally cleanup) := by
  refine main.bindExit fun saved => clean.bindExit ?_
  intro e
  cases e <;> exact .finish

end ClosedBody

namespace Closed

structure Slot (r : Runtime) (e : Entry) : Prop where
  basic : BasicRequest e.request
  promise : e.pair.promise < r.nextRef
  result : e.resultRef < r.nextRef
  cell : e.pair.cell < r.world.next
  pending : r.world.promises e.pair.promise = some (.pending [])
  unused : r.world.cells e.pair.cell = some (e.pair.promise,false)
  free : r.world.promises e.resultRef = none

structure Memory (r : Runtime) (q : List Entry) : Prop where
  promises : ∀ p, r.nextRef ≤ p → r.world.promises p = none
  cells : ∀ i, r.world.next ≤ i → r.world.cells i = none
  slots : ∀ e ∈ q, Slot r e
  distinct : q.Pairwise (fun a b => a.pair.promise ≠ b.pair.promise)

variable {r u : Runtime} {q : List Entry} {e : Entry} {req : Request}

theorem Memory.allocate (good : Memory r q)
    (later : r.nextRef < u.nextRef) (next : r.world.next < u.world.next)
    (promises : ∀ p, p ≠ r.nextRef → u.world.promises p = r.world.promises p)
    (cells : ∀ i, i ≠ r.world.next → u.world.cells i = r.world.cells i) :
    Memory u q := by
  constructor
  · intro p hp
    have before := Nat.lt_of_lt_of_le later hp
    rw [promises p (Nat.ne_of_gt before)]
    exact good.promises _ (Nat.le_of_lt before)
  · intro i hi
    have before := Nat.lt_of_lt_of_le next hi
    rw [cells i (Nat.ne_of_gt before)]
    exact good.cells _ (Nat.le_of_lt before)
  · intro x hx
    have ok := good.slots x hx
    exact ⟨ok.basic, Nat.lt_trans ok.promise later, Nat.lt_trans ok.result later,
      Nat.lt_trans ok.cell next, (promises _ (Nat.ne_of_lt ok.promise)).trans ok.pending,
      (cells _ (Nat.ne_of_lt ok.cell)).trans ok.unused,
      (promises _ (Nat.ne_of_lt ok.result)).trans ok.free⟩
  · exact good.distinct

theorem Memory.release (good : Memory r (e :: q))
    (later : r.nextRef = u.nextRef) (next : r.world.next = u.world.next)
    (promises : ∀ p, p ≠ e.pair.promise → u.world.promises p = r.world.promises p)
    (cells : ∀ i, i ≠ e.pair.cell → u.world.cells i = r.world.cells i) :
    Memory u q := by
  have head := good.slots e (.head _)
  obtain ⟨fresh,tail⟩ := List.pairwise_cons.mp good.distinct
  constructor
  · intro p hp
    rw [← later] at hp
    rw [promises p (Nat.ne_of_gt (Nat.lt_of_lt_of_le head.promise hp))]
    exact good.promises _ hp
  · intro i hi
    rw [← next] at hi
    rw [cells i (Nat.ne_of_gt (Nat.lt_of_lt_of_le head.cell hi))]
    exact good.cells _ hi
  · intro x hx
    have slot := good.slots x (.tail _ hx)
    have different := Ne.symm (fresh x hx)
    have otherCell : x.pair.cell ≠ e.pair.cell := by
      intro eq
      have h := slot.unused
      rw [eq, head.unused] at h
      exact different (congrArg Prod.fst (Option.some.inj h.symm))
    have otherResult : x.resultRef ≠ e.pair.promise := by
      intro eq
      have h := slot.free
      rw [eq, head.pending] at h
      contradiction
    exact ⟨slot.basic, later ▸ slot.promise, later ▸ slot.result, next ▸ slot.cell,
      (promises _ different).trans slot.pending, (cells _ otherCell).trans slot.unused,
      (promises _ otherResult).trans slot.free⟩
  · exact tail

def inserted (r : Runtime) (req : Request) : Entry :=
  ⟨req, ⟨r.nextRef, r.world.next⟩, r.nextRef + 1⟩

def reserved (r : Runtime) : Runtime :=
  let u := (r.world.putStatus r.nextRef (.pending [])).mark ⟨r.nextRef, r.world.next⟩ false
  {r with nextRef := r.nextRef + 2, world := {u with next := r.world.next + 1}}

theorem Memory.create (good : Memory r q) :
    Promises.create r.nextRef r.world =
      some (⟨r.nextRef, r.world.next⟩, (reserved r).world) := by
  simp [Promises.create, Promises.issue, _root_.guard,
    good.promises _ (Nat.le_refl _), Promises.State.putStatus, good.cells _ (Nat.le_refl _)]
  rfl

theorem Memory.reserve (good : Memory r q) (basic : BasicRequest req) :
    Memory (reserved r) (q ++ [inserted r req]) := by
  have previous : Memory (reserved r) q := good.allocate
    (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.lt_succ_self _)
    (fun p ne => by simp [reserved, Promises.State.mark, Promises.State.putStatus, ne])
    (fun i ne => by simp [reserved, Promises.State.mark, Promises.State.putStatus, ne])
  refine ⟨previous.promises, previous.cells, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with old | new
    · exact previous.slots _ old
    cases List.mem_singleton.mp new
    refine ⟨basic, Nat.lt_add_of_pos_right (by decide : 0 < 2), Nat.lt_succ_self _,
      Nat.lt_succ_self _, Promises.State.putStatus_here _ _ _, Promises.State.mark_here _ _ _, ?_⟩
    simp [inserted, reserved, Promises.State.mark, Promises.State.putStatus,
      good.promises _ (Nat.le_succ _)]
  · refine List.pairwise_append.mpr ⟨good.distinct, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    cases List.mem_singleton.mp hb
    exact Nat.ne_of_lt (good.slots a ha).promise

def paid (w : Promises.State) (pair : Promises.Resolver) (out : Outcome) : Promises.State :=
  ((w.mark pair true).putStatus pair.promise (.settled out)).record (.settle pair.promise out)

private theorem pay {w : Promises.State} {pair : Promises.Resolver}
    (pending : w.promises pair.promise = some (.pending [])) (out : Outcome) :
    Promises.settle pair.promise out (w.mark pair true) = some (paid w pair out) := by
  rw [Promises.settle_fifo out (s := w.mark pair true) (rs := []) pending]
  simp only [List.map_nil, List.append_nil]
  rfl

def notification (r : Runtime) (v : Primitive.Value) : Runtime :=
  let pair : Promises.Resolver := ⟨r.nextRef, r.world.next⟩
  let w := paid (reserved r).world pair (.ok (.prim v))
  {r with
    nextRef := r.nextRef + 1
    world := {w with jobs := w.jobs ++ [.reaction (.resume r.nextRef) (.ok (.prim v))]}}

theorem Memory.notified (good : Memory r q) (v : Primitive.Value) :
    Memory (notification r v) q := by
  apply good.allocate (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  · intro p ne
    simp [notification, paid, reserved, Promises.State.record, Promises.State.putStatus,
      Promises.State.mark, ne]
  · intro i ne
    simp [notification, paid, reserved, Promises.State.record, Promises.State.putStatus,
      Promises.State.mark, ne]

theorem Memory.schedule (good : Memory r q) (v : Primitive.Value) :
    ∃ w, Promises.promiseResolve {} r.nextRef (.prim v) r.world = some (r.nextRef,w) ∧
      Promises.subscribe r.nextRef r.nextRef w = some (notification r v).world := by
  let pair : Promises.Resolver := ⟨r.nextRef,r.world.next⟩
  let w := (reserved r).world
  have unused : w.cells pair.cell = some (pair.promise,false) := Promises.State.mark_here _ _ _
  have pending : w.promises pair.promise = some (.pending []) := Promises.State.putStatus_here _ _ _
  refine ⟨paid w pair (.ok (.prim v)), ?_, ?_⟩
  · have resolved : Promises.resolve {} pair (.prim v) w =
        some (paid w pair (.ok (.prim v))) := by
      rw [Promises.resolve, Promises.claim_open _ unused]
      exact pay pending _
    simp only [Promises.promiseResolve, good.create, Option.bind_eq_bind, Option.bind_some]
    change (do some (r.nextRef, ← Promises.resolve {} pair (.prim v) w)) = _
    rw [resolved]
    rfl
  · exact Promises.subscribe_settled (out := .ok (.prim v)) r.nextRef
      (Promises.State.putStatus_here _ _ _)

def updated (r : Runtime) (e : Entry) (reply : Reply) : Runtime :=
  let w := match reply with
    | .error reason => paid r.world e.pair (.error reason)
    | .ok it =>
      let t := {r.world with heap := put r.world.heap e.resultRef (iteratorObject it)}
      paid (t.record (.getThen e.resultRef)) e.pair (.ok (.ref e.resultRef))
  {r with world := w, history := r.history ++ [⟨e, reply⟩]}

theorem Memory.responded (good : Memory r (e :: q)) (reply : Reply) :
    Memory (updated r e reply) q := by
  refine good.release (by cases reply <;> rfl) (by cases reply <;> rfl) ?_ ?_
  all_goals cases reply
  all_goals intro p ne; simp [updated, paid, Promises.State.mark, Promises.State.putStatus,
    Promises.State.record, ne]

theorem Slot.complete_eq (openSlot : Slot r e) (reply : Reply) :
    complete {} e reply r.world = some (updated r e reply).world := by
  cases reply with
  | error reason =>
    simp only [complete, openSlot.unused, beq_self_eq_true, _root_.guard, ↓reduceIte,
      pure, Option.bind_eq_bind, Option.bind_some]
    rw [Promises.reject, Promises.claim_open _ openSlot.unused]
    exact pay openSlot.pending _
  | ok it =>
    have different : e.resultRef ≠ e.pair.promise := by
      intro eq
      have missing := openSlot.free
      rw [eq, openSlot.pending] at missing
      contradiction
    let t := {r.world with heap := put r.world.heap e.resultRef (iteratorObject it)}
    have resolve : Promises.resolve {} e.pair (.ref e.resultRef) t =
        some (paid (t.record (.getThen e.resultRef)) e.pair (.ok (.ref e.resultRef))) := by
      rw [Promises.resolve, Promises.claim_open (s := t) _ openSlot.unused]
      have absent : (t.mark e.pair true).promises e.resultRef = none := openSlot.free
      have getter : ordinaryGet ({} : Promises.Host).hooks ({} : Promises.Host).fuel
          e.resultRef Promises.thenKey (.ref e.resultRef) t.heap =
          some ⟨t.heap, .ok .undef, []⟩ :=
        iteratorObject_getThen _ 63 r.world.heap e.resultRef it
      simp only [Promises.resolveValue, different, ↓reduceIte, absent, Option.isSome_none,
        Bool.false_eq_true]
      change (do
        let out ← ordinaryGet ({} : Promises.Host).hooks ({} : Promises.Host).fuel
          e.resultRef Promises.thenKey (.ref e.resultRef) t.heap
        Promises.useThen {} e.pair.promise e.resultRef out.result
          (((t.mark e.pair true).record (.getThen e.resultRef)).objects out)) = _
      rw [getter]
      simp only [Option.bind_eq_bind, Option.bind_some, Promises.State.objects,
        List.map_nil, List.append_nil]
      exact pay (w := t.record (.getThen e.resultRef)) openSlot.pending _
    simpa [complete, openSlot.unused, openSlot.free, different, _root_.guard, updated, t] using resolve

def clearing (r : Runtime) : Runtime := {r with world := {r.world with jobs := []}}

theorem Memory.clear (good : Memory r q) : Memory (clearing r) q := by
  refine ⟨good.promises, good.cells, ?_, good.distinct⟩
  intro x hx
  have old := good.slots x hx
  exact ⟨old.basic, old.promise, old.result, old.cell, old.pending, old.unused, old.free⟩

theorem initial_memory (first : Ref) : Memory ⟨{}, first, []⟩ [] :=
  ⟨(fun _ _ => rfl), (fun _ _ => rfl), (fun _ mem => by cases mem), .nil⟩

end Closed
end ECMA.AsyncGenerators
