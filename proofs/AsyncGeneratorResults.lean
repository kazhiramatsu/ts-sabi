import AsyncGeneratorProjection

/- Completing a request publishes a fresh iterator result in the heap.
   Later deliveries use different result references. A rejection
   preserves earlier result objects and publishes no wrapper of its own. -/
namespace ECMA.AsyncGenerators.Projection
open Objects ECMA.AsyncGenerators.Closed
open Generators (IteratorResult Reply Request)

def Visible (w : Promises.State) (x : Response) : Prop :=
  ∀ it, x.reply = .ok it → w.heap x.entry.resultRef = iteratorObject it

structure Results (r : Runtime) (q : List Entry) : Prop where
  past : ∀ x ∈ r.history, x.entry.resultRef < r.nextRef ∧ Visible r.world x ∧
    ∀ e ∈ q, x.entry.resultRef ≠ e.resultRef
  distinct : q.Pairwise (fun a b => a.resultRef ≠ b.resultRef)

section
variable {r : Runtime} {q : List Entry} {e : Entry} {w : Promises.State}
    {x : Response} {it : IteratorResult}

theorem Visible.properties (seen : Visible w x) (ok : x.reply = .ok it) :
    (w.heap x.entry.resultRef).own doneKey = some {kind := .data (.bool it.done) true} ∧
    (w.heap x.entry.resultRef).own valueKey = some {kind := .data it.value true} := by
  rw [seen it ok]
  exact ⟨rfl,rfl⟩

theorem delivered_result (done : x.Delivered w) (visible : Visible w x) (ok : x.reply = .ok it) :
    w.promises x.entry.pair.promise = some (.fulfilled (.ref x.entry.resultRef)) ∧
    w.heap x.entry.resultRef = iteratorObject it := by
  refine ⟨?_,visible it ok⟩
  simpa [Response.outcome,Promises.Status.settled,ok] using done.1

theorem delivered_rejection {err : Abrupt} (done : x.Delivered w) (erroneous : x.reply = .error err) :
    w.promises x.entry.pair.promise = some (.rejected err) := by
  simpa [Response.outcome,Promises.Status.settled,erroneous] using done.1

theorem results_initial (first : Ref) : Results ⟨{},first,[]⟩ [] :=
  ⟨(fun _ h => by cases h),.nil⟩

theorem Results.clear (ok : Results r q) : Results (clearing r) q :=
  ⟨fun x mem => (ok.past x mem),ok.distinct⟩

theorem Results.notified (ok : Results r q) (v : Primitive.Value) :
    Results (notification r v) q := by
  refine ⟨?_,ok.distinct⟩
  intro response mem
  obtain ⟨lt,seen,diff⟩ := ok.past response mem
  exact ⟨Nat.lt_succ_of_lt lt,seen,diff⟩

theorem Results.reserve (ok : Results r q) (mem : Memory r q) (req : Request) :
    Results (reserved r) (q ++ [inserted r req]) := by
  constructor
  · intro response used
    obtain ⟨lt,seen,diff⟩ := ok.past response used
    refine ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt lt),seen,?_⟩
    intro p hit
    rcases List.mem_append.mp hit with old | fresh
    · exact diff p old
    · cases List.mem_singleton.mp fresh
      exact Nat.ne_of_lt (Nat.lt_succ_of_lt lt)
  · refine List.pairwise_append.mpr ⟨ok.distinct,List.pairwise_singleton _ _,?_⟩
    intro a ha b hb
    cases List.mem_singleton.mp hb
    exact Nat.ne_of_lt (Nat.lt_succ_of_lt (mem.slots a ha).result)

private theorem prior (reply : Reply) (diff : x.entry.resultRef ≠ e.resultRef)
    (seen : Visible r.world x) : Visible (updated r e reply).world x := by
  intro found present
  cases reply with
  | error => exact seen found present
  | ok it =>
    change put r.world.heap e.resultRef (iteratorObject it) x.entry.resultRef = _
    rw [put_other _ _ diff,seen found present]

private theorem fresh (r : Runtime) (e : Entry) (reply : Reply) :
    Visible (updated r e reply).world ⟨e,reply⟩ := by
  intro found present
  cases present
  exact put_here _ _ _

theorem Results.respond (ok : Results r (e :: q)) (mem : Memory r (e :: q)) (reply : Reply) :
    Results (updated r e reply) q := by
  obtain ⟨diff,tail⟩ := List.pairwise_cons.mp ok.distinct
  refine ⟨?_,tail⟩
  intro response used
  change response ∈ r.history ++ [⟨e,reply⟩] at used
  rcases List.mem_append.mp used with old | current
  · obtain ⟨lt,seen,before⟩ := ok.past response old
    exact ⟨lt,prior reply (before e (.head _)) seen,fun a ha => before a (.tail _ ha)⟩
  · cases List.mem_singleton.mp current
    exact ⟨(mem.slots e (.head _)).result,fresh _ _ _,diff⟩

end
end ECMA.AsyncGenerators.Projection
