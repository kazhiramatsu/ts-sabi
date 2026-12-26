import AsyncGeneratorObservation

/- Sequential consumption of a fresh intrinsic async generator. The
   consumer uses resume tag zero. Generator tags come from the fresh
   reference supply after reserving the request and its iterator result.
   Install the reaction immediately, including on pending requests. -/
namespace ECMA.AsyncGenerators.Consumer
open Objects ECMA.AsyncGenerators.Closed
open Generators (Reply)
open Promises (Outcome)

def attach (p : Ref) (s : AsyncGenerators.State) : Option AsyncGenerators.State := do
  let (promise,w) ← Promises.promiseResolve {} s.nextRef (.ref p) s.world
  let subscribed ← Promises.subscribe promise 0 w
  return {s with world := subscribed}

def watching (r : Runtime) (e : Entry) : Runtime :=
  {r with world := r.world.putStatus e.pair.promise (.pending [.resume 0])}

def queued (w : Promises.State) (out : Outcome) : Promises.State :=
  {w with jobs := w.jobs ++ [.reaction (.resume 0) out]}

def posted (s : AsyncGenerators.State) (out : Outcome) : AsyncGenerators.State :=
  {s with world := queued s.world out}

-- Only the first segment installs the await reaction. Later segments
-- start with it registered, while the generator awaits a primitive.
def segment (r : Runtime) (e : Entry) (work : Work) (installed : Bool) :
    Option AsyncGenerators.State := do
  let t ← drive {} e work (if installed then watching r e else r) []
  if installed then some t else attach e.pair.promise t

section
variable {r : Runtime} {e : Entry} {s : AsyncGenerators.State} {p : Ref} {out : Outcome}

theorem attach_pending (openSlot : s.world.promises p = some (.pending [])) :
    attach p s = some {s with world := s.world.putStatus p (.pending [.resume 0])} := by
  have present : (s.world.promises p).isSome := by simp [openSlot]
  rw [attach,Promises.native_reuse {} _ _ p present]
  simp only [Option.bind_eq_bind,Option.bind_some,Promises.subscribe_pending 0 openSlot]
  rfl

theorem attach_settled (done : s.world.promises p = some (.settled out)) :
    attach p s = some (posted s out) := by
  have present : (s.world.promises p).isSome := by simp [done]
  rw [attach,Promises.native_reuse {} _ _ p present]
  simp only [Option.bind_eq_bind,Option.bind_some,Promises.subscribe_settled 0 done]
  rfl

private theorem paid_watch (w : Promises.State) (pair : Promises.Resolver) (out : Outcome) :
    Promises.settle pair.promise out
      ((w.putStatus pair.promise (.pending [.resume 0])).mark pair true) =
      some (queued (paid w pair out) out) := by
  have pending : ((w.putStatus pair.promise (.pending [.resume 0])).mark pair true).promises
      pair.promise = some (.pending [.resume 0]) := Promises.State.putStatus_here _ _ _
  rw [Promises.settle_fifo out pending]
  have same : ((w.putStatus pair.promise (.pending [.resume 0])).mark pair true).putStatus
      pair.promise (.settled out) = (w.mark pair true).putStatus pair.promise (.settled out) := by
    simp only [Promises.State.putStatus,Promises.State.mark]
    congr 1
    funext x
    by_cases eq : x = pair.promise <;> simp [eq]
  rw [same]
  rfl

theorem watched_complete (slot : Slot r e) (reply : Reply) :
    complete {} e reply (watching r e).world =
      some (queued (updated r e reply).world (Response.mk e reply).outcome) := by
  have unused : (watching r e).world.cells e.pair.cell = some (e.pair.promise,false) := slot.unused
  cases reply with
  | error reason =>
    simp only [complete,unused,beq_self_eq_true,_root_.guard,↓reduceIte,
      pure,Option.bind_eq_bind,Option.bind_some]
    rw [Promises.reject,Promises.claim_open _ unused]
    exact paid_watch r.world _ _
  | ok it =>
    have diff : e.resultRef ≠ e.pair.promise := by
      intro eq
      have absent := slot.free
      rw [eq,slot.pending] at absent
      contradiction
    have free : (watching r e).world.promises e.resultRef = none := by
      simp [watching,Promises.State.putStatus,diff,slot.free]
    let t := {r.world with heap := put r.world.heap e.resultRef (iteratorObject it)}
    let w := t.putStatus e.pair.promise (.pending [.resume 0])
    have resolve : Promises.resolve {} e.pair (.ref e.resultRef) w =
        some (queued (paid (t.record (.getThen e.resultRef)) e.pair (.ok (.ref e.resultRef)))
          (.ok (.ref e.resultRef))) := by
      rw [Promises.resolve,Promises.claim_open (s := w) _ unused]
      have absent : (w.mark e.pair true).promises e.resultRef = none := free
      have getter : ordinaryGet ({} : Promises.Host).hooks ({} : Promises.Host).fuel
          e.resultRef Promises.thenKey (.ref e.resultRef) w.heap =
          some ⟨w.heap,.ok .undef,[]⟩ := iteratorObject_getThen _ 63 r.world.heap e.resultRef it
      simp only [Promises.resolveValue,diff,↓reduceIte,absent,Option.isSome_none,Bool.false_eq_true]
      change (do
        let found ← ordinaryGet ({} : Promises.Host).hooks ({} : Promises.Host).fuel
          e.resultRef Promises.thenKey (.ref e.resultRef) w.heap
        Promises.useThen {} e.pair.promise e.resultRef found.result
          (((w.mark e.pair true).record (.getThen e.resultRef)).objects found)) = _
      rw [getter]
      simp only [Option.bind_eq_bind,Option.bind_some,Promises.State.objects,
        List.map_nil,List.append_nil]
      exact paid_watch (t.record (.getThen e.resultRef)) _ _
    simp [complete,unused,diff,free,_root_.guard]
    exact resolve

theorem watched_notify (good : Memory r [e]) (v : Primitive.Value) :
    ∃ w, Promises.promiseResolve {} r.nextRef (.prim v) (watching r e).world = some (r.nextRef,w) ∧
      Promises.subscribe r.nextRef r.nextRef w = some (watching (notification r v) e).world := by
  have old := (good.slots e (.head _)).promise
  have free : Memory (watching r e) [] := by
    refine ⟨?_,good.cells,by nofun,.nil⟩
    intro p hp
    have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le old hp)
    simp [watching,Promises.State.putStatus,ne,good.promises _ hp]
  have commute : notification (watching r e) v = watching (notification r v) e := by
    simp only [watching,notification,reserved,paid,Promises.State.putStatus,
      Promises.State.mark,Promises.State.record]
    congr 2
    funext x
    by_cases eq : x = e.pair.promise
    · simp [eq,Nat.ne_of_lt old]
    · simp [eq]
  obtain ⟨w,ready,queued⟩ := free.schedule v
  rw [commute] at queued
  exact ⟨w,ready,queued⟩

end
end ECMA.AsyncGenerators.Consumer
