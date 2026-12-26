import AsyncArrayFoldRun

/- ECMA-262 2025 §§7.4.13 and 27.1.6.2.2. Both abrupt loop exits must
   close the async-from-sync wrapper. A pristine Array iterator has no
   return method. The wrapper resolves immediately with an ordinary
   {value: undefined, done: true} object. The parent must still await it. -/
namespace ECMA.AsyncArrayFind
open Objects
open AsyncFunctions (Body runSegment advance)
open AsyncArrayFold (Ready base pair wrapper child opened boxed noticed popped config
  record cursor finish heap result)

inductive ExitMode where
  | viaBreak
  | viaReturn
  deriving DecidableEq

def resume (mode : ExitMode) (y : Int) (out : Promises.Outcome) : Body :=
  match mode with
  | .viaBreak => (ForAwait.afterClose .normal out).followedBy (finish y)
  | .viaReturn => ForAwait.afterClose (.returned (.big y)) out

def closing (xs : List Int) (mode : ExitMode) (y : Int) : Body :=
  match mode with
  | .viaBreak => (ForAwait.close (config xs) record .normal).followedBy (finish y)
  | .viaReturn => ForAwait.close (config xs) record (.returned (.big y))

theorem closing_eq (xs : List Int) (mode : ExitMode) (y : Int) :
    closing xs mode y = .spawn (ForAwait.Adapter.close (config xs) cursor)
      (fun p => .wait p (resume mode y)) := by cases mode <;> rfl'

theorem successful_close (mode : ExitMode) (y : Int) (w : Ref) :
    resume mode y (.ok (.ref w)) = finish y := by cases mode <;> rfl'

theorem failed_close (mode : ExitMode) (y : Int) (e : Abrupt) :
    resume mode y (.error e) = Body.raise e := by cases mode <;> rfl'

theorem ordinary_iterator {xs : List Int} {h : Heap} (pristine : h 11 = heap 11) :
    ForAwait.lookup (config xs) cursor.iterator GeneratorDelegate.returnKey h = some ⟨h,.ok .undef,[]⟩ := by
  apply ForAwait.lookup_none
  simp [GeneratorDelegate.getMethod,GeneratorDelegate.get,config,ForAwait.Config.protocol,
    ordinaryGet,Bind.bind,bindAction,current,cursor,pristine]
  rfl

-- Reference wrapper n 0 is reserved for close. Every ordinary next()
-- uses a positive remaining count instead.
def closed (n : Nat) (s : AsyncFunctions.State) : AsyncFunctions.State :=
  let w := wrapper n 0
  let b := boxed (opened s) w none
  let t := noticed b (child s) w
  {b with world := {(t.putStatus s.fresh (.fulfilled (.ref w))).record
    (.settle s.fresh (.ok (.ref w))) with jobs := []}}

def waitingClose (n : Nat) (s : AsyncFunctions.State) (mode : ExitMode) (y : Int) :=
  let w := wrapper n 0
  let t := closed n s
  t.save ⟨pair n,resume mode y⟩ {t.world with jobs := [.reaction (.resume s.nextTag) (.ok (.ref w))]}

def afterClose (n : Nat) (s : AsyncFunctions.State) (mode : ExitMode) (y : Int) :=
  popped (waitingClose n s mode y) s.nextTag

section
variable {xs : List Int} {s : AsyncFunctions.State} {i n : Nat}

theorem missing_return (pristine : s.world.heap 11 = heap 11) :
    runSegment (config xs).host (child s) (ForAwait.Adapter.close (config xs) cursor) (opened s) =
      runSegment (config xs).host (child s) (.ret (.ref (wrapper xs.length 0)))
        (boxed (opened s) (wrapper xs.length 0) none) := by
  have found := ordinary_iterator (xs := xs) (h := (opened s).world.heap) pristine
  rw [ForAwait.Adapter.close,ForAwait.performed found,AsyncArrayFold.unchanged]
  exact AsyncArrayFold.box_result (wrapper xs.length 0) none

theorem resolve_close (ready : Ready xs.length i s) (pristine : s.world.heap 11 = heap 11) :
    runSegment (config xs).host (child s) (ForAwait.Adapter.close (config xs) cursor) (opened s) =
      some (closed xs.length s) := by
  rw [missing_return pristine]
  let w := wrapper xs.length 0
  let b := boxed (opened s) w none
  have lo : w < base xs.length := by unfold w wrapper base; omega
  have smaller : w < s.fresh := Nat.lt_trans lo ready.before
  have unused : b.world.cells (child s).cell = some ((child s).promise,false) := by
    simp [b,boxed,opened]
  have ordinary : b.world.promises w = none := by
    simp [b,boxed,opened,Promises.State.putStatus,Promises.State.mark,
      Nat.ne_of_lt smaller,ready.below _ lo]
  have atResult : b.world.heap w = ForAwait.Adapter.result .undef true := put_here _ _ _
  have lookup := AsyncArrayFold.missing_then (xs := xs) atResult
  have resolved := Promises.getter_noncallable unused (Nat.ne_of_lt smaller) ordinary lookup rfl
  have pending : (noticed b (child s) w).promises (child s).promise = some (.pending []) :=
    Promises.State.putStatus_here _ _ _
  rw [Body.ret,runSegment,AsyncFunctions.exitOutcome,Promises.forward,resolved]
  change Option.bind (Promises.settle _ _ (noticed b (child s) w)) _ = _
  rw [Promises.settle_fifo _ pending]
  have idle : (noticed b (child s) w).jobs = [] := ready.idle
  rw [idle]
  rfl

theorem close_pauses (mode : ExitMode) (y : Int) (ready : Ready xs.length i s)
    (pristine : s.world.heap 11 = heap 11) :
    runSegment (config xs).host (pair xs.length) (closing xs mode y) s =
      some (waitingClose xs.length s mode y) := by
  let t := closed xs.length s
  have settled : t.world.promises s.fresh = some (.settled (.ok (.ref (wrapper xs.length 0)))) :=
    Promises.State.putStatus_here _ _ _
  have reuse := Promises.native_reuse (config xs).host t.fresh t.world s.fresh (by simp [settled])
  have vacant : t.suspended t.nextTag = none := ready.tags _ .refl
  rw [closing_eq,AsyncFunctions.spawn_order (AsyncArrayFold.open_wrapper ready)
    (resolve_close ready pristine)]
  change runSegment _ _ (.wait (.ref s.fresh) _) t = _
  simp [runSegment,AsyncFunctions.suspend,_root_.guard,vacant,reuse,
    Promises.subscribe_settled _ settled]
  rfl

theorem after_close_ready (mode : ExitMode) (y : Int) (ready : Ready n i s) :
    Ready n i (afterClose n s mode y) := by
  have before : base n < s.fresh := ready.before
  have earlier : 0 < s.world.next := ready.earlier
  refine ⟨⟨?_,?_,Nat.lt_succ_of_lt (Nat.lt_succ_of_lt before),Nat.lt_succ_of_lt earlier,
    ?_,?_,?_,rfl⟩,?_,?_⟩
  · simp [afterClose,popped,waitingClose,closed,noticed,boxed,opened,AsyncFunctions.State.clear,
      AsyncFunctions.State.save,Promises.State.record,Promises.State.putStatus,Promises.State.objects,
      Promises.State.mark,pair,Nat.ne_of_lt before]
    exact ready.pending
  · simp [afterClose,popped,waitingClose,closed,noticed,boxed,opened,AsyncFunctions.State.clear,
      AsyncFunctions.State.save,Promises.State.record,Promises.State.putStatus,Promises.State.objects,
      Promises.State.mark,pair,child,Nat.ne_of_lt earlier]
    exact ready.unused
  · intro p hp
    change s.fresh+2 ≤ p at hp
    have lt := Nat.lt_of_succ_lt hp
    simp [afterClose,popped,waitingClose,closed,noticed,boxed,opened,AsyncFunctions.State.clear,
      AsyncFunctions.State.save,Promises.State.record,Promises.State.putStatus,Promises.State.objects,
      Promises.State.mark,Nat.ne_of_gt lt,ready.refs _ (Nat.le_of_lt lt)]
  · intro q hq
    change s.world.next+1 ≤ q at hq
    simp [afterClose,popped,waitingClose,closed,noticed,boxed,opened,AsyncFunctions.State.clear,
      AsyncFunctions.State.save,Promises.State.record,Promises.State.putStatus,Promises.State.objects,
      Promises.State.mark,child,Nat.ne_of_gt hq,ready.cells _ (Nat.le_of_lt hq)]
  · intro q hq
    change s.nextTag+1 ≤ q at hq
    simp [afterClose,popped,waitingClose,closed,boxed,opened,AsyncFunctions.State.clear,
      AsyncFunctions.State.save,Nat.ne_of_gt hq,ready.tags _ (Nat.le_of_lt hq)]
  · intro p hp
    simp [afterClose,popped,waitingClose,closed,noticed,boxed,opened,AsyncFunctions.State.clear,
      AsyncFunctions.State.save,Promises.State.record,Promises.State.putStatus,Promises.State.objects,
      Promises.State.mark,Nat.ne_of_lt (Nat.lt_trans hp before),ready.below _ hp]
  · have ne : 16 ≠ wrapper n 0 := by unfold wrapper; omega
    change AsyncArrayFold.index (put s.world.heap (wrapper n 0) _) = _
    simp only [AsyncArrayFold.index,put_other _ _ ne]
    exact ready.position

theorem after_close_calls (mode : ExitMode) (y : Int) :
    AsyncArrayFold.cursorCalls (afterClose n s mode y) = AsyncArrayFold.cursorCalls s := by
  simp [AsyncArrayFold.cursorCalls,afterClose,popped,waitingClose,closed,noticed,boxed,opened,
    AsyncFunctions.State.clear,AsyncFunctions.State.save,Promises.State.record,
    Promises.State.putStatus,Promises.State.objects,Promises.State.mark]

theorem close_job (mode : ExitMode) (y : Int) {t : AsyncFunctions.State}
    (cont : runSegment (config xs).host (pair xs.length) (finish y)
      (afterClose xs.length s mode y) = some t) :
    AsyncFunctions.step (config xs).host (waitingClose xs.length s mode y) = some (t,none) := by
  refine AsyncArrayFold.dispatch (tag := s.nextTag) (frame := ⟨pair xs.length,resume mode y⟩)
    rfl ?_ (Nat.lt_succ_self _) ?_
  · simp [waitingClose,closed,boxed,opened,AsyncFunctions.State.save]
  · simp only [successful_close]
    exact cont

end
end ECMA.AsyncArrayFind
