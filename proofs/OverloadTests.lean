import OverloadRead

namespace ECMA.Overloads.Tests
open Source

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private def ts := letters r#"
export function keep(text: string): string;
export function keep(data: string | symbol): string | symbol;
export function keep(x: unknown): unknown {
    return x;
}"#

private def js := letters "export function keep(x) { return x; }"
private theorem readGood : (readPair ts js).isSome = true := by rfl'
private def good := (readPair ts js).get readGood
private theorem paired : Corresponds ts js good :=
  readPair_iff.mp (Option.some_get readGood).symm
private theorem valid : ProgramCorrect ts js := paired.allProved (by rfl')

example : good.names = ["keep.1", "keep.2", "keep.implementation"].map letters := by rfl'
example : CorrectAt ts js good 0 := paired.correctAt (by rfl')
example : CorrectAt ts js good 1 := paired.correctAt (by rfl')
example (input : Assertions.Input) : good.script.execute input = input := by rfl'
example (input : Assertions.Input) : good.script.invoke (letters "keep.1") input = none := by rfl'

-- The implementation accepts numbers but neither declaration exposes them.
example : good.implementation.argument.Accepts (.prim (.num .nan)) := by trivial
example : ¬good.exposed (.prim (.num .nan)) := by
  intro exposed
  obtain ⟨s, mem, inside⟩ := exposed
  have invalid : good.overloads.all (fun t => !t.argument.holds (.prim (.num .nan))) = true := by rfl'
  have bad := List.all_eq_true.mp invalid s mem
  simp [(s.argument.holds_iff _).mpr inside] at bad

example (v : Assertions.Input) (admitted : good.exposed v) :
    ∃ out, (readTS ts).bind (fun a => a.script.invoke good.script.name v) = some out ∧
      (readJS js).bind (fun p => p.invoke good.script.name v) = some out ∧
      good.implementation.result.Accepts out ∧
      ∀ s ∈ good.overloads, s.argument.Accepts v → s.result.Accepts out :=
  paired.public_result valid v admitted

private def body := r#"{
    if (typeof x === "function") { return null; }
    if (!x && typeof x === "bigint") { return "zero"; }
    return x;
}"#

private def faultTS := letters (r#"
export function probe(x: object): object;
export function probe(x: object | null): object | null;
export function probe(x: bigint): bigint;
export function probe(x: unknown): unknown "# ++ body)
private def faultJS := letters ("export function probe(x) " ++ body)
private theorem readFault : (readPair faultTS faultJS).isSome = true := by rfl'
private def faulty := (readPair faultTS faultJS).get readFault
private theorem pair : Corresponds faultTS faultJS faulty :=
  readPair_iff.mp (Option.some_get readFault).symm

private def callable : Witness := ⟨.fn, .null⟩
private def zero : Witness := ⟨.zeroBig, .text [122,101,114,111]⟩
private theorem first : faulty.verdicts[0]? = some (some callable) := by rfl'
private theorem third : faulty.verdicts[2]? = some (some zero) := by rfl'

example : zero.returned.tokens = "text 4 122 101 114 111" := by rfl'
example : (Returned.text []).tokens = "text 0" := by rfl'
example : (Returned.big (-7)).tokens = "big -7" := by rfl'
example : faulty.verdicts = [some callable, none, some zero, none] := by rfl'
example : CounterexampleAt faultTS faultJS faulty 0 callable := pair.exposesAt first
example : ¬CorrectAt faultTS faultJS faulty 0 := pair.refutedAt first
example : CorrectAt faultTS faultJS faulty 1 := pair.correctAt (by rfl')
example : CounterexampleAt faultTS faultJS faulty 2 zero := pair.exposesAt third
example : ¬CorrectAt faultTS faultJS faulty 2 := pair.refutedAt third
example : CorrectAt faultTS faultJS faulty 3 := pair.correctAt (by rfl')
example : ¬ProgramCorrect faultTS faultJS := pair.refutedProgram third
example : (readJS faultJS).bind (fun p => p.invoke faulty.script.name (.prim (.big 0))) =
    some (.prim (.str [122,101,114,111])) := (pair.exposesAt third).replay.2
example (id : Nat) : faulty.script.execute (.fn id) = .prim .null := by rfl'
example (id : Nat) : faulty.script.execute (.obj id) = .obj id := by rfl'

private def unsupported (text : String) := (readTS (letters text)).isNone
private def unhandled (text : String) := (readJS (letters text)).isNone

example : readPair ts faultJS = none := by rfl'
example : readPair ts (letters "export function keep(x) { return 0n; }") = none := by rfl'
example : readPair ts (letters "export function keep(y) { return y; }") = none := by rfl'
example : readJS ts = none := by rfl'
example : readTS js = none := by rfl'

private def plain := "export function f(x: unknown): unknown { return x; }"
private def front := "export function f(x: string): string;"

example : [
    plain, front, front ++ "export function g(x: unknown): unknown { return x; }",
    front ++ "export function f(x: bigint): unknown { return x; }",
    front ++ "function f(x: unknown): unknown { return x; }",
    "export function f(x: string & number): number;" ++ plain,
    "export function f(x: never): number;" ++ plain,
    "export function f(x: any): unknown;" ++ plain,
    "export function f(x?: string): string;" ++ plain,
    "export function f<T>(x: T): T;" ++ plain,
    "export function f(x: string, y: number): string;" ++ plain,
    "export function f(x: string): string" ++ plain,
    front ++ plain ++ plain
  ].all unsupported = true := by rfl'

example : [
    "export function f(x: string) { return x; }", "function f(x) { return x; }",
    "export function f(x) { return\nx; }", "export function f(x) { return\rx; }",
    "export function f(x) { return\r\nx; }", "export function f(x) { return 01n; }",
    "export function f(x) { return 0x10n; }", "export function f(x) { return x(); }",
    "export function f(x) { if (x) return x; }",
    "export function f(x) { if (check(x)) return x; return 0; }",
    "export function f(x) { return x; return 1; }",
    "export function f(x) { return !x === null; }",
    "export function f(x) { return x; } export { f as g };",
    "export function f(undefined) { return undefined; }"
  ].all unhandled = true := by rfl'

end ECMA.Overloads.Tests
