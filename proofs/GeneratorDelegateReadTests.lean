import GeneratorDelegateRead
import GeneratorDelegateTests

namespace ECMA.GeneratorDelegate.ReadTests
open Objects Source
open Generators (Request)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

-- Snapshots of async/delegate.ts and the ESNext output of tsc-rs.
private def source := letters "export function* relay(xs: Iterable<bigint, bigint, bigint>): Generator<bigint, bigint, bigint> {
    try {
        const last = yield* xs;
        yield last;
        return last;
    } finally {
        yield -1n;
    }
}
"
private def emitted := letters "export function* relay(xs) {
    try {
        const last = yield* xs;
        yield last;
        return last;
    }
    finally {
        yield -1n;
    }
}
"

private def file : File :=
  let name := letters "last"
  ⟨letters "relay", letters "xs", .protect
    (.delegate (some name) (.emit (.captured name) (.ret (.captured name))))
    (.emit (.big (-1)) .done) .done⟩

private theorem pair : Corresponds source emitted file := by
  apply readPair_iff.mp
  rfl'

example : ProgramCorrect source emitted := by
  apply verify
  rfl'

example (value : Val) (qs : List Request) :
    ∃ batch, runFile (readTS source) (letters "relay") Relay.host 1 (Relay.heap value) qs = some batch ∧
      runFile (readJS emitted) (letters "relay") Relay.host 1 (Relay.heap value) qs = some batch ∧
      History Relay.host (file.start 1) (Relay.heap value) qs batch ∧
      batch.heap = Relay.heap value ∧ batch.replies.length = qs.length :=
  pair.relay value qs

private def replies (v : Val) (qs : List Request) :=
  (runFile (readJS emitted) file.name Relay.host 1 (Relay.heap v) qs).map Batch.replies

private def shared : Reply := .ok (.shared 3)
private def yielded (v : Val) : Reply := .ok (.ordinary ⟨v,false⟩)
private def done (v : Val) : Reply := .ok (.ordinary ⟨v,true⟩)
private def thrown (v : Val) : Reply := .error (.thrown v)
private def next : Request := .next .undef
private def cleanup := yielded (.big (-1))

-- The first next argument is ignored. Delegation always passes one
-- undefined argument, then forwards the caller's values unchanged.
example (v first : Val) :
    (runFile (readJS emitted) file.name Relay.host 1 (Relay.heap v) [.next first,next]).map
      (fun b => (b.replies,b.events)) =
    some ([shared,shared], [.call 20 (.ref 1) [], .call 21 (.ref 2) [.undef],
      .call 21 (.ref 2) [.undef]]) := by
  rw [pair.2]
  rfl'

example (v first : Val) (id : Ref) :
    replies v [.next first,.next (.ref id),next,next] =
      some [shared,yielded v,cleanup,done v] := by
  unfold replies
  rw [pair.2]
  rfl'

-- Return skips the captured-value continuation. The delegate can
-- recover from throw and invoke that same continuation normally.
example (v arg : Val) : replies v [next,.return arg,next] =
    some [shared,cleanup,done v] := by
  unfold replies
  rw [pair.2]
  rfl'

example (v reason : Val) : replies v [next,.throw reason,next,next] =
    some [shared,yielded v,cleanup,done v] := by
  unfold replies
  rw [pair.2]
  rfl'

example (v arg reason : Val) : replies v [next,.return arg,.throw reason] =
    some [shared,cleanup,thrown reason] := by
  unfold replies
  rw [pair.2]
  rfl'

example (v reason : Val) : replies v [.throw reason,next] =
    some [thrown reason,done .undef] := by
  unfold replies
  rw [pair.2]
  rfl'

private def ts (body : String) := letters
  ("export function* relay(xs: Iterable<bigint, bigint, bigint>): Generator<bigint, bigint, bigint> {" ++ body ++ "}")
private def js (body : String) := letters ("export function* relay(xs) {" ++ body ++ "}")

private def direct := "return yield* xs;"
private def two := "const a = yield* xs; const b = yield* xs; yield a; return b;"
private def recovered := "try { return yield* xs; } catch { return 0n; } finally { yield 2n; }"
private def branch := "const x = yield* xs; if (x) { yield x; } return 7n;"
private def raw (code : String) (cfg : Tests.Config) (qs : List Request) :=
  (runFile (readJS (js code)) file.name (Tests.host cfg) 1 (Tests.heap cfg) qs).map Batch.replies

example : ProgramCorrect (ts two) (js two) := by
  apply verify
  rfl'
example : ProgramCorrect (ts recovered) (js recovered) := by
  apply verify
  rfl'
example : ProgramCorrect (ts branch) (js branch) := by
  apply verify
  rfl'

open Tests (first again fail finish)

example : raw direct {} [first,again] =
    some [Tests.shared 10,Tests.returned 120] := by rfl'
example : raw direct {throwing := .absent} [first,fail] =
    some [Tests.shared 10,Tests.bad] := by rfl'
example : raw direct {throwing := .absent,returning := .methodError} [first,fail] =
    some [Tests.shared 10,Tests.raised 43] := by rfl'
example : raw direct {returning := .unfinished} [first,finish,again] =
    some [Tests.shared 10,Tests.shared 11,Tests.returned 120] := by rfl'
example : raw two {} [first,again,fail,again] =
    some [Tests.shared 10,Tests.shared 10,Tests.yielded 120,Tests.returned 122] := by rfl'
example : raw recovered {next := .getterError} [first,again] =
    some [Tests.yielded 2,Tests.returned 0] := by rfl'
example : raw "yield* xs; return yield 3n;" {} [first,again,finish] =
    some [Tests.shared 10,Tests.yielded 3,Tests.returned 8] := by rfl'

-- Any change to either independently parsed program invalidates the pair.
example : ¬ ProgramCorrect (ts direct) (js "yield* xs; return 0n;") := by
  rw [← program_iff]
  exact Bool.false_ne_true
example : readPair source (js direct) = none := by rfl'
example : readPair (ts two) (js branch) = none := by rfl'
example : readJS source = none := by rfl'
example : readTS emitted = none := by rfl'
example : readJS (js "return yield\n* xs;") = none := by rfl'
example : readJS (js "return\nyield* xs;") = none := by rfl'
example : readJS (js "return yield* other;") = none := by rfl'
example : readJS (js "return yield* xs();") = none := by rfl'
example : readJS (js "yield* xs; return yield* xs + 1n;") = none := by rfl'
example : readJS (js "yield* xs; return missing;") = none := by rfl'
example : readJS (js "yield* xs; return 0n; mutate();") = none := by rfl'
example : readJS (js "const xs = yield* xs; return xs;") = none := by rfl'
example : readJS (js "const a = yield* xs; const a = yield* xs; return a;") = none := by rfl'
example : readJS (js "try { const x = yield* xs; } finally { yield x; } return 0n;") =
    none := by rfl'
example : readJS (js "return 1n;") = none := by rfl'
example : readJS (js "yield* xs;") = none := by rfl'
example : readJS (js "yield* xs; return 7;") = none := by rfl'
example : readJS (emitted ++ letters "function other() {}") = none := by rfl'
example : readJS (letters "export async function* relay(xs){ return yield* xs; }") = none := by rfl'
example : readTS (letters "export function* relay(xs: Iterable<bigint, bigint, number>):
    Generator<bigint, bigint, bigint> { return yield* xs; }") = none := by rfl'

end ECMA.GeneratorDelegate.ReadTests
