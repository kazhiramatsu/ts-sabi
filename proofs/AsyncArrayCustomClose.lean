import AsyncArrayFindRun

/- An independent check of the close path when a custom wrapper around
   the array iterator supplies a return getter. These iterators are not
   values in the stable, pristine-array source contract. -/
namespace ECMA.AsyncArrayFind.Custom
open Objects
open AsyncFunctions (Body runSegment)
open GeneratorDelegate (Cursor nextKey returnKey doneKey valueKey)
open ForAwait (changed)

def closeBody (cfg : ForAwait.Config) (c : Cursor) (mode : ExitMode) (y : Int) : Body :=
  match mode with
  | .viaBreak => (ForAwait.close cfg ⟨c,true⟩ .normal).followedBy (AsyncArrayFold.finish y)
  | .viaReturn => ForAwait.close cfg ⟨c,true⟩ (.returned (.big y))

section
variable {cfg : ForAwait.Config} {c : Cursor} {s t : AsyncFunctions.State}
  {pair wrapper : Promises.Resolver} {f r : Ref} {e : Abrupt}
  {h₁ h₂ h₃ h₄ : Heap} {a b d g : List Objects.Event} {done value : Val}

theorem close_spawn (mode : ExitMode) (y : Int)
    (allocated : AsyncFunctions.allocate s = some (wrapper,t)) :
    runSegment cfg.host pair (closeBody cfg c mode y) s =
      (runSegment cfg.host wrapper (ForAwait.Adapter.close cfg c) t >>= fun u =>
        runSegment cfg.host pair (.wait (.ref wrapper.promise) (resume mode y)) u) := by
  have shape : closeBody cfg c mode y = .spawn (ForAwait.Adapter.close cfg c)
      (fun v => .wait v (resume mode y)) := by cases mode <;> rfl'
  rw [shape,runSegment,allocated]
  rfl

theorem getter_error
    (bad : GeneratorDelegate.getMethod cfg.protocol c.iterator returnKey s.world.heap =
      some ⟨h₁,.error e,a⟩) :
    runSegment cfg.host wrapper (ForAwait.Adapter.close cfg c) s =
      runSegment cfg.host wrapper (.raise e) (changed s h₁ a) := by
  rw [ForAwait.Adapter.close,ForAwait.failed (ForAwait.lookup_error bad)]

theorem return_error
    (found : GeneratorDelegate.getMethod cfg.protocol c.iterator returnKey s.world.heap =
      some ⟨h₁,.ok (some f),a⟩)
    (called : cfg.host.hooks f (.ref c.iterator) [] h₁ = some ⟨h₂,.error e,b⟩) :
    runSegment cfg.host wrapper (ForAwait.Adapter.close cfg c) s =
      runSegment cfg.host wrapper (.raise e)
        (changed (changed s h₁ a) h₂ (.call f (.ref c.iterator) [] :: b)) := by
  rw [ForAwait.Adapter.close,ForAwait.performed (ForAwait.lookup_some found)]
  exact ForAwait.failed (s := changed s h₁ a) (op := ForAwait.invoke cfg c.iterator f)
    (call_result called)

theorem return_called
    (found : GeneratorDelegate.getMethod cfg.protocol c.iterator returnKey s.world.heap =
      some ⟨h₁,.ok (some f),a⟩)
    (called : cfg.host.hooks f (.ref c.iterator) [] h₁ = some ⟨h₂,.ok value,b⟩) :
    runSegment cfg.host wrapper (ForAwait.Adapter.close cfg c) s =
      runSegment cfg.host wrapper (ForAwait.Adapter.unpack cfg c (cfg.wrapper 0) false value)
        (changed (changed s h₁ a) h₂ (.call f (.ref c.iterator) [] :: b)) := by
  rw [ForAwait.Adapter.close,ForAwait.performed (ForAwait.lookup_some found)]
  exact ForAwait.performed (s := changed s h₁ a) (op := ForAwait.invoke cfg c.iterator f)
    (k := ForAwait.Adapter.unpack cfg c (cfg.wrapper 0) false) (call_result called)

theorem return_waits
    (found : GeneratorDelegate.getMethod cfg.protocol c.iterator returnKey s.world.heap =
      some ⟨h₁,.ok (some f),a⟩)
    (called : cfg.host.hooks f (.ref c.iterator) [] h₁ = some ⟨h₂,.ok (.ref r),b⟩)
    (readDone : ForAwait.get cfg r doneKey h₂ = some ⟨h₃,.ok done,d⟩)
    (readValue : ForAwait.get cfg r valueKey h₃ = some ⟨h₄,.ok value,g⟩) :
    runSegment cfg.host wrapper (ForAwait.Adapter.close cfg c) s =
      runSegment cfg.host wrapper
        (.wait value (ForAwait.Adapter.unwrap cfg c (cfg.wrapper 0) done.truth false))
        (changed (changed (changed (changed s h₁ a) h₂
          (.call f (.ref c.iterator) [] :: b)) h₃ d) h₄ g) := by
  let calledState := changed (changed s h₁ a) h₂ (.call f (.ref c.iterator) [] :: b)
  rw [return_called found called,ForAwait.Adapter.unpack,
    ForAwait.performed (s := calledState) readDone,
    ForAwait.performed (s := changed calledState h₃ d) readValue]

end

inductive Kind where
  | absent
  | missing
  | success
  | unfinished
  | getThrows
  | nonCallable
  | callThrows
  | primitive
  | doneThrows
  | valueThrows
  | valueRejects
  deriving DecidableEq

def accessor (f : Ref) : Descriptor := ⟨.accessor (some f) none,true,true⟩

def customHeap (kind : Kind) : Heap
  | 11 => if kind == .absent then AsyncArrayFold.heap 11
      else {props := [(nextKey,⟨.data (.ref 21) true,true,true⟩),(returnKey,accessor 22)]}
  | 24 => {props := [(doneKey,accessor 25),(valueKey,accessor 26)]}
  | x => AsyncArrayFold.heap x

def customHooks (xs : List Int) (kind : Kind) : Hooks
  | 22,.ref 11,[] =>
    match kind with
    | .missing => ret .undef
    | .getThrows => abrupt (.thrown (.big 22))
    | .nonCallable => ret (.big 0)
    | _ => ret (.ref 23)
  | 23,.ref 11,[] =>
    match kind with
    | .callThrows => abrupt (.thrown (.big 23))
    | .primitive => ret (.big 0)
    | _ => ret (.ref 24)
  | 25,.ref 24,[] =>
    if kind == .doneThrows then abrupt (.thrown (.big 25))
    else ret (.bool (kind != .unfinished))
  | 26,.ref 24,[] =>
    match kind with
    | .valueThrows => abrupt (.thrown (.big 26))
    | .valueRejects => ret (.ref 27)
    | _ => ret (.big 9)
  | f,receiver,args => AsyncArrayFold.hooks xs f receiver args

def config (xs : List Int) (kind : Kind) : ForAwait.Config :=
  {host := {fuel := 1,hooks := customHooks xs kind,callable := fun f => f == 20 || f == 21 || f == 23}
   wrapper := AsyncArrayFold.wrapper xs.length}

def startState (kind : Kind) (n : Nat) : AsyncFunctions.State :=
  {world := {heap := customHeap kind
             promises := fun p => if p = 27 && kind == .valueRejects
               then some (.rejected (.thrown (.big 27))) else none}
   fresh := AsyncArrayFold.base n}

def run (xs : List Int) (kind : Kind) (mode : ExitMode) (test : Int → Bool)
    (fallback : Int) (jobs : Nat) :=
  let cfg := config xs kind
  AsyncFunctions.run cfg.host
    (ForAwait.forAwait cfg 10 (xs.length+1) fallback (visit mode test) AsyncArrayFold.finish)
    jobs (startState kind xs.length)

def extraJobs : Kind → Nat
  | .success | .unfinished | .valueRejects => 2
  | _ => 1

def expected (x : Int) : Kind → Promises.Status
  | .getThrows => .rejected (.thrown (.big 22))
  | .nonCallable | .primitive => .rejected (.error .typeError)
  | .callThrows => .rejected (.thrown (.big 23))
  | .doneThrows => .rejected (.thrown (.big 25))
  | .valueThrows => .rejected (.thrown (.big 26))
  | .valueRejects => .rejected (.thrown (.big 27))
  | _ => .fulfilled (.big x)

def cleanupCalls : Kind → List (Ref × Ref)
  | .absent => []
  | .missing | .getThrows | .nonCallable => [(22,11)]
  | .callThrows | .primitive => [(22,11),(23,11)]
  | .doneThrows => [(22,11),(23,11),(25,24)]
  | _ => [(22,11),(23,11),(25,24),(26,24)]


def report (x unread : Int) (kind : Kind) (mode : ExitMode) :
    Option (Ref × Option Promises.Status × List Promises.Job × Nat × List (Ref × Ref)) := do
  let (p,t) ← run [x,unread] kind mode (fun _ => true) 0 (2 + extraJobs kind)
  return (p,t.world.promises p,t.world.jobs,t.nextTag,AsyncArrayFold.cursorCalls t)

-- A concrete family of return hooks, quantified over both exit modes,
-- arbitrary selected values, and an arbitrary unread second element.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
theorem first_match (x unread : Int) (kind : Kind) (mode : ExitMode) :
    report x unread kind mode = some (AsyncArrayFold.base 2,some (expected x kind),[],
      2 + extraJobs kind,(20,10) :: (21,11) :: cleanupCalls kind) := by
  cases kind <;> cases mode <;> rfl'

end ECMA.AsyncArrayFind.Custom
