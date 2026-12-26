import OverloadType

namespace ECMA.Overloads.TypeTests
open Source
open ECMA.Assertions (Input)

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

-- Bind the tests to the same complete TS files as the CLI, without any JS.
def route := letters (include_str "overloads/route.ts")
def overlap := letters (include_str "overloads/overlap.ts")
def fault := letters (include_str "overloads/fault.ts")
def shadow := letters (include_str "overloads/shadow.ts")

private def Report (text : List Nat) (names : List String) (answers : List (Option Witness)) :=
  ∃ f, Parsed text f ∧ f.names = names.map letters ∧ f.verdicts = answers

private theorem report {ts : List Nat} {names : List String} {answers : List (Option Witness)}
    (ok : (readTS ts).map (fun f => (f.names, f.verdicts)) = some (names.map letters, answers)) :
    Report ts names answers := by
  obtain ⟨f, input, eq⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨f, readTS_iff.mp input, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2⟩

private theorem routeReport : Report route
    ["route.1","route.2","route.3","route.4","route.5","route.implementation"]
    [none,none,none,none,none,none] := report (by rfl')

theorem routeCorrect : TypeCorrect route := by
  obtain ⟨_, src, _, answers⟩ := routeReport
  exact src.allProved (by rw [answers]; rfl)

private theorem overlapReport : Report overlap
    ["describe.1","describe.2","describe.3","describe.4","describe.implementation"]
    [none,none,none,none,none] := report (by rfl')

theorem overlapCorrect : TypeCorrect overlap := by
  obtain ⟨_, src, _, answers⟩ := overlapReport
  exact src.allProved (by rw [answers]; rfl)

example {f : File} (src : Parsed overlap f) (v : Input) (inside : f.exposed v) :
    ∃ u, (readTS overlap).bind (fun a => a.script.invoke f.script.name v) = some u ∧
      f.implementation.result.Accepts u ∧
      ∀ sig ∈ f.overloads, sig.argument.Accepts v → sig.result.Accepts u :=
  src.public_result overlapCorrect v inside

private theorem faultReport : Report fault
    ["faulty.1","faulty.2","faulty.3","faulty.4","faulty.5","faulty.6","faulty.implementation"]
    [some ⟨.emptyText, .bool false⟩, some ⟨.zeroBig, .text [122, 101, 114, 111]⟩,
     some ⟨.fn, .null⟩, some ⟨.null, .big (-7)⟩, none, none, none] := report (by rfl')

theorem faultSignatures : ∃ f, Parsed fault f ∧ ¬ TypeCorrectAt fault f 0 ∧
    ¬ TypeCorrectAt fault f 1 ∧ ¬ TypeCorrectAt fault f 2 ∧ ¬ TypeCorrectAt fault f 3 ∧
    TypeCorrectAt fault f 4 ∧ TypeCorrectAt fault f 5 ∧ TypeCorrectAt fault f 6 := by
  obtain ⟨f, src, _, answers⟩ := faultReport
  exact ⟨f, src, src.refutedAt (by rw [answers]; rfl), src.refutedAt (by rw [answers]; rfl),
    src.refutedAt (by rw [answers]; rfl), src.refutedAt (by rw [answers]; rfl),
    src.correctAt (by rw [answers]; rfl), src.correctAt (by rw [answers]; rfl),
    src.correctAt (by rw [answers]; rfl)⟩

theorem faultReplay :
    (readTS fault).bind (fun f => f.script.invoke (letters "faulty") (.prim (.big 0))) =
      some (.prim (.str [122, 101, 114, 111])) := by
  obtain ⟨f, src, _, answers⟩ := faultReport
  have hit : f.verdicts[1]? = some (some ⟨.zeroBig, .text [122, 101, 114, 111]⟩) := by
    rw [answers]; rfl
  have actual := (src.exposesAt hit).replay
  have name : f.script.name = letters "faulty" := by
    have parsed := readTS_iff.mpr src
    have concrete : (readTS fault).map (fun g => g.script.name) = some (letters "faulty") := by rfl'
    rw [parsed] at concrete
    exact Option.some.inj concrete
  rw [name] at actual
  exact actual

-- A first overload accepting unknown does not silence a later, stronger
-- signature. The representative and the real input may have distinct payloads.
private theorem shadowReport : Report shadow
    ["pick.1","pick.2","pick.3","pick.4","pick.implementation"]
    [none,none,some ⟨.zeroNumber, .argument⟩,some ⟨.fn, .argument⟩,none] := report (by rfl')

def ReturnedOutside (i : Nat) (v : Input) :=
  ∃ f s, Parsed shadow f ∧ f.clauses[i]? = some s ∧ s.argument.Accepts v ∧
    (readTS shadow).bind (fun a => a.script.invoke f.script.name v) = some v ∧
    ¬ s.result.Accepts v

private theorem zeroCase (v : Input) (zero : v.sample = .zeroNumber) : ReturnedOutside 2 v := by
  obtain ⟨f, src, _, answers⟩ := shadowReport
  have hit : f.verdicts[2]? = some (some ⟨.zeroNumber, .argument⟩) := by rw [answers]; rfl
  obtain ⟨s, pos, inside, actual, wrong⟩ := (src.exposesAt hit).replayClass v zero
  exact ⟨f, s, src, pos, inside, actual, wrong⟩

theorem negativeZero : ReturnedOutside 2 (.prim (.num .negZero)) := zeroCase _ rfl
theorem nan : ReturnedOutside 2 (.prim (.num .nan)) := zeroCase _ rfl

theorem callable (id : Nat) : ReturnedOutside 3 (.fn id) := by
  obtain ⟨f, src, _, answers⟩ := shadowReport
  have hit : f.verdicts[3]? = some (some ⟨.fn, .argument⟩) := by rw [answers]; rfl
  obtain ⟨s, pos, inside, actual, wrong⟩ := (src.exposesAt hit).replayClass (.fn id) rfl
  exact ⟨f, s, src, pos, inside, actual, wrong⟩

-- A deliberately ill-typed source isolates the private implementation
-- domain. The model must still check its annotation independently.
def unsafeImpl := letters "export function bad(x: bigint): bigint;
export function bad(x: string | bigint): bigint { return x; }"

theorem implementationFailure :
    ∃ f, TypeCorrectAt unsafeImpl f 0 ∧
      TypeCounterexampleAt unsafeImpl f 1 ⟨.emptyText, .argument⟩ ∧ ¬ TypeCorrect unsafeImpl := by
  have data : Report unsafeImpl ["bad.1","bad.implementation"]
      [none, some ⟨.emptyText, .argument⟩] := report (by rfl')
  obtain ⟨f, src, _, answers⟩ := data
  have hit : f.verdicts[1]? = some (some ⟨.emptyText, .argument⟩) := by rw [answers]; rfl
  exact ⟨f, src.correctAt (by rw [answers]; rfl), src.exposesAt hit, src.refutedProgram hit⟩

def emptyDomain := letters "export function impossible(x: string & number): bigint;
export function impossible(x: unknown): unknown { return x; }"

theorem noFabricatedWitness : ¬ ∃ f i w, TypeCounterexampleAt emptyDomain f i w := by
  have reject : readTS emptyDomain = none := by rfl'
  rintro ⟨f, i, w, src, _⟩
  rw [readTS_iff.mpr src] at reject
  contradiction

end ECMA.Overloads.TypeTests
