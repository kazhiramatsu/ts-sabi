import ForAwaitRead

/- A native async iterable with zero or one bigint item. The first
   method call creates an iterator. Its next method exposes that item
   once, then reports completion. The optional return method can throw,
   reject, or violate the iterator protocol. Calls are observable and
   the return method writes a marker before completing.

   The guarantee below is operational. Its domain quantifies over
   every bigint item, empty input, and every return behavior defined
   here. Arbitrary host executions have separate trace correspondence.
   There is no assumption that an arbitrary AsyncIterable terminates. -/
namespace ECMA.ForAwait
open Objects
open GeneratorDelegate (Cursor nextKey returnKey)
open AsyncFunctions (Body)

namespace First

inductive Closing where
  | absent
  | normal
  | getterError (n : Int)
  | callError (n : Int)
  | rejection (n : Int)
  | primitive
  deriving DecidableEq

def property (x : Ref) : Descriptor := ⟨.data (.ref x) true, true, true⟩

def heap (item : Option Int) : Heap
  | 10 => {props := [(.sym 1, property 20)]}
  | 11 => {props := [(nextKey, property 21), (returnKey, ⟨.accessor (some 22) none, true, true⟩)]}
  | 12 => match item with
    | some n => Adapter.result (.big n) false
    | none => Adapter.result .undef true
  | 13 | 14 => Adapter.result .undef true
  | _ => {}

def hooks (mode : Closing) : Hooks
  | 20, .ref 10, [] => ret (.ref 11)
  | 21, .ref 11, [] => fun h =>
    let result := if (h 15).extensible then 12 else 13
    some ⟨put h 15 {extensible := false}, .ok (.ref result), []⟩
  | 22, .ref 11, [] => match mode with
    | .absent => ret .undef
    | .getterError n => abrupt (.thrown (.big n))
    | _ => ret (.ref 23)
  | 23, .ref 11, [] => fun h =>
    let result : Promises.Outcome := match mode with
      | .callError n => .error (.thrown (.big n))
      | .rejection _ => .ok (.ref 40)
      | .primitive => .ok (.big 0)
      | _ => .ok (.ref 14)
    some ⟨put h 16 {extensible := false}, result, []⟩
  | _, _, _ => unsupported

def config (mode : Closing) : Config :=
  { host := {hooks := hooks mode, callable := fun f => 20 ≤ f && f ≤ 23}
    wrapper := (50 + ·) }

def initial (item : Option Int) (mode : Closing) : AsyncFunctions.State :=
  {world := {
    heap := heap item
    promises := fun p => if p = 40 then match mode with
      | .rejection n => some (.rejected (.thrown (.big n)))
      | _ => none
    else none }
   fresh := 100}

structure Report where
  status : Option Promises.Status
  calls : List Ref
  written : Bool
  ticks : Nat
  jobs : List Promises.Job := []

def observe (result : Ref × AsyncFunctions.State) : Report :=
  let (p,t) := result
  let calls := t.world.events.filterMap fun
    | .object (.call fn _ _) => some fn
    | _ => none
  ⟨t.world.promises p, calls, !(t.world.heap 16).extensible, t.nextTag, t.world.jobs⟩

-- A throw from the body has priority over any failure of return.
def Closing.status (prior : Promises.Outcome) (mode : Closing) : Promises.Status :=
  match prior, mode with
  | .error e, _ => .rejected e
  | .ok _, .getterError n | .ok _, .callError n | .ok _, .rejection n =>
    .rejected (.thrown (.big n))
  | .ok _, .primitive => .rejected (.error .typeError)
  | .ok value, _ => .fulfilled value

def Closing.report (mode : Closing) (prior : Promises.Outcome) : Report :=
  let result := some (mode.status prior)
  match mode with
  | .absent | .getterError _ => ⟨result, [20,21,22], false, 1, []⟩
  | .callError _ => ⟨result, [20,21,22,23], true, 1, []⟩
  | _ => ⟨result, [20,21,22,23], true, 2, []⟩

def expectedItem (fallback : Int) (mode : Closing) : Decision → Report
  | .more => ⟨some (.fulfilled (.big fallback)), [20,21,21], false, 2, []⟩
  | .leave => mode.report (.ok (.big fallback))
  | .returned n => mode.report (.ok (.big n))
  | .raised n => mode.report (.error (.thrown (.big n)))

def expected (f : File) (mode : Closing) (item : Option Int) : Report :=
  let fallback := f.fallback.eval (fun _ => 0)
  match item with
  | none => ⟨some (.fulfilled (.big fallback)), [20,21], false, 1, []⟩
  | some x => expectedItem fallback mode (f.decideAt x)

def execute (f : File) (mode : Closing) (item : Option Int) (jobs : Nat) :=
  AsyncFunctions.run (config mode).host (f.body (config mode) 10 2) jobs (initial item mode)

def record : Record := ⟨⟨11, .ref 21⟩, false⟩

def dispatchOne (f : File) (mode : Closing) (s : AsyncFunctions.State) (p : Ref)
    (d : Decision) : Option (AsyncFunctions.State × Option Promises.Resume) := do
  let cfg := config mode
  let (world, _) ← Promises.step cfg.host s.world
  let next := d.visit.exec cfg record (loop cfg record f.visit f.finish 1) f.finish
  let t ← AsyncFunctions.runSegment cfg.host ⟨p,0⟩ next ({s with world}.clear 0)
  return (t,none)

def dispatch (f : File) (mode : Closing) (x : Int) (d : Decision) (remaining : Nat) :
    Option (Ref × AsyncFunctions.State) := do
  let cfg := config mode
  let (p, s) ← AsyncFunctions.start cfg.host (f.body cfg 10 2) (initial (some x) mode)
  let next : Option AsyncFunctions.State := do
    let (t, none) ← dispatchOne f mode s p d | none
    AsyncFunctions.advance cfg.host remaining t
  return (p, ← next)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem first_delivery (f : File) (mode : Closing) (x : Int) (n : Nat) :
    execute f mode (some x) (n+1) = dispatch f mode x (f.decideAt x) n := by
  simp only [execute, AsyncFunctions.run, AsyncFunctions.advance, dispatch]
  rfl'

theorem empty (f : File) (mode : Closing) :
    (execute f mode none 1).map observe = some (expected f mode none) := by rfl'

theorem positive (fallback : Int) (mode : Closing) (choice : Decision) :
    1 ≤ (expectedItem fallback mode choice).ticks := by
  cases choice <;> cases mode <;> exact Nat.succ_le_succ (Nat.zero_le _)

-- All the quantifiers are symbolic, including the iterator element,
-- body operands, and the reasons thrown or rejected by return.
theorem dispatch_report (f : File) (mode : Closing) (x : Int) (choice : Decision) :
    let expected := expectedItem (f.fallback.eval (fun _ => 0)) mode choice
    (dispatch f mode x choice (expected.ticks - 1)).map observe = some expected := by
  cases choice with
  | more => rfl'
  | leave | returned | raised => cases mode <;> rfl'

theorem total (f : File) (mode : Closing) (item : Option Int) :
    (execute f mode item (expected f mode item).ticks).map observe = some (expected f mode item) := by
  cases item with
  | none => exact empty f mode
  | some x =>
    have pos : 1 ≤ (expected f mode (some x)).ticks := positive _ _ _
    rw [← Nat.sub_add_cancel pos, first_delivery]
    exact dispatch_report f mode x _

def runText (reading : Option File) (name : Ident) (mode : Closing) (item : Option Int)
    (jobs : Nat) : Option Report :=
  (runFile reading name (config mode) 10 2 jobs (initial item mode)).map observe

theorem by_name (f : File) (mode : Closing) (item : Option Int) :
    runText (some f) f.name mode item (expected f mode item).ticks = some (expected f mode item) := by
  simpa [runText, runFile, execute, _root_.guard] using total f mode item

end First

-- Pair equality covers arbitrary hosts, including partial runs. Exact
-- completion, number of jobs, return effects and call order are required
-- on the specified empty / singleton iterable domain.
def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧
    (∀ name cfg source pulls jobs s,
      runFile (readTS ts) name cfg source pulls jobs s =
        runFile (readJS js) name cfg source pulls jobs s) ∧
    (∀ (mode : First.Closing) (item : Option Int),
      let report := First.expected f mode item
      First.runText (readTS ts) f.name mode item report.ticks = some report ∧
      First.runText (readJS js) f.name mode item report.ticks = some report)

variable {ts js : List Nat} {f : File}

theorem Corresponds.correct (pair : Corresponds ts js f) : ProgramCorrect ts js := by
  refine ⟨f, pair, pair.run_eq, ?_⟩
  intro mode item
  rw [pair.1, pair.2]
  exact ⟨First.by_name f mode item, First.by_name f mode item⟩

theorem Corresponds.first (pair : Corresponds ts js f) {x : Int} {choice : Decision}
    (decision : f.decideAt x = choice) (mode : First.Closing) :
    let report := First.expectedItem (f.fallback.eval (fun _ => 0)) mode choice
    First.runText (readTS ts) f.name mode (some x) report.ticks = some report ∧
    First.runText (readJS js) f.name mode (some x) report.ticks = some report := by
  rw [pair.1, pair.2, ← decision]
  exact ⟨First.by_name f mode (some x), First.by_name f mode (some x)⟩

theorem verify (parsed : readPair ts js = some f) : ProgramCorrect ts js :=
  (readPair_iff.mp parsed).correct

theorem program_iff : ProgramCorrect ts js ↔ (readPair ts js).isSome = true := by
  constructor
  · rintro ⟨file, pair, _⟩
    simp [readPair_iff.mpr pair]
  · intro parsed
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp parsed
    exact verify found

end ECMA.ForAwait
