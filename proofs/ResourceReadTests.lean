import ResourceLaws

namespace ECMA.Resources.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def normal := "let log = x;
    {
        using a = { [Symbol.dispose]() { log = log * 10n + 1n; } };
        await using b = { async [Symbol.asyncDispose]() { log = log * 10n + 2n; } };
        await using c = { [Symbol.dispose]() { log = log * 10n + 3n; } };
    }
    return log;"
private def nested := "let log = x;
    try {
        using a = { [Symbol.dispose]() { log = log * 10n + 1n; throw x + 1n; } };
        await using b = { async [Symbol.asyncDispose]() { log = log * 10n + 2n; throw x + 2n; } };
        throw x;
    } catch (e) {
        if (e instanceof SuppressedError && e.suppressed instanceof SuppressedError && !(e.suppressed.suppressed instanceof SuppressedError)) {
            return log + e.error * 100n + e.suppressed.error * 10n + e.suppressed.suppressed;
        }
        throw e;
    }"

private def claim := "result===1000n*x+321n"
private def incorrect := "result===1000n*x+123n"
private def recovered := "result===211n*x+141n"
private def ts (body : String) (post := claim) := letters (
  "export async function use(x:bigint):Promise<bigint>{" ++ body ++
  "}function use_ensures(x:bigint,result:bigint):boolean{return " ++ post ++ ";}")
private def js (body : String) (post := claim) (name := "use") := letters (
  "export async function " ++ name ++ "(x){" ++ body ++ "}function " ++ name ++
  "_ensures(x,result){return " ++ post ++ ";}")
private def block (s : String) := "let log=x;{" ++ s ++ "}return log;"
private def badTS := ts normal incorrect
private def badJS := js normal incorrect
private def failure := block "await using a={ [Symbol.dispose](){ log=log+1n;throw log; }};"
private def item := "using a={ [Symbol.dispose](){ log=log+1n; }};"
private def pair := block ("await " ++ item)

set_option linter.unusedSimpArgs false in
private theorem valid : ProgramCorrect (ts normal) (js normal) ∧
    ProgramCorrect (ts nested recovered) (js nested recovered) := by
  constructor <;> apply verify
  case left.parsed => rfl'
  case right.parsed => rfl'
  all_goals
    intros
    simp [Source.letters,Numeral.digit,File.judge,File.output,File.args,
      Program.observation, Program.cleanup, Program.body, entries, Literal.entry, dispose,
      loop, step, Disposal.flush, Disposal.record, invoke, handlers, Code.call, raised, fail,
      locals, xName, logName, nested_catch, observe_normal, observe_throw,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put] <;> grind

example (x : Int) : check (ts normal) (js normal) x = some true := program_iff.mp valid.1 x
example (x : Int) : check (ts nested recovered) (js nested recovered) x = some true :=
  program_iff.mp valid.2 x
example : terminal (ts normal) (js normal) 340282366920938463463374607431768211457 =
    some 340282366920938463463374607431768211457321 := by decide +kernel
example : terminal (ts nested recovered) (js nested recovered) (-2) = some (-281) := by decide +kernel
example : ¬ ProgramCorrect badTS badJS := by apply failed_at (-2); decide +kernel
example : ∃ f, Corresponds badTS badJS f ∧ Execution badTS badJS f (-2) (.ok (-1679)) ∧
    f.Asserts (-2) (-1679) false := wrong_result (by decide +kernel) (by decide +kernel)
example : ¬ ProgramCorrect (ts failure) (js failure) ∧
    ∃ f, Corresponds (ts failure) (js failure) f ∧
    Execution (ts failure) (js failure) f 5 (.error (.thrown (.big 6))) := rejected_at (by rfl')
example : terminal (ts failure) (js failure) 5 = none := by decide +kernel
example : check (ts failure) (js failure) 5 = some false := by decide +kernel
example : terminal (ts pair) (js pair) 5 = some 6 := by decide +kernel
example : terminal (ts (block "using a=null;")) (js (block "using a=null;")) 5 = some 5 := by decide +kernel
example : terminal (ts (block "await using a=null;")) (js (block "await using a=null;")) 5 =
    some 5 := by decide +kernel
example : readPair (ts normal) badJS = none := by decide +kernel
example : readPair (ts nested recovered) (js normal recovered) = none := by decide +kernel
example : readPair (ts (block item)) (js pair) = none := by decide +kernel
example : readPair (ts (block "using a=null;")) (js (block "await using a=null;")) =
    none := by decide +kernel
example : readPair (ts (block "using a=null;")) (js (block "using b=null;")) = none := by decide +kernel
example : readJS (js (block "")) = none := by decide +kernel
example : readJS (js (block (item ++ item))) = none := by decide +kernel
example : readJS (js (block "using log=null;")) = none := by decide +kernel
example : readJS (js (block "using x=null;")) = none := by decide +kernel
example : readJS (js (block (item ++ "using Symbol=null;"))) = none := by decide +kernel
example : readJS (js pair claim "Symbol") = none := by decide +kernel
example : readJS (js nested recovered "SuppressedError") = none := by decide +kernel
example : readJS (js pair claim "Promise") = none := by decide +kernel
example : readJS (js (block "using a={ [Symbol.asyncDispose](){log=x;} };")) = none := by decide +kernel
example : readJS (js (block "using a={ async [Symbol.asyncDispose](){log=x;} };")) =
    none := by decide +kernel
example : readJS (js (block "await using a={ async [Symbol.dispose](){log=x;} };")) =
    none := by decide +kernel
example : readJS (js (block "await using a={ [Symbol.dispose](){log=outside;} };")) =
    none := by decide +kernel
example : readJS (js (block "await using a={ [Symbol.dispose](){log=x;throw this;} };")) =
    none := by decide +kernel
example : readJS (js (block "await using a={ [Symbol.dispose](){log=x;return 1n;} };")) =
    none := by decide +kernel
example : readJS (js (block "await using a={ [Symbol.dispose](){log=x;throw\n1n;} };")) =
    none := by decide +kernel
example : readJS (js (block "await\nusing a=null;")) = none := by decide +kernel
example : readJS (js (block "using\na=null;")) = none := by decide +kernel
example : readJS (js (block "await using a=null")) = none := by decide +kernel
example : readJS (js (block "await using a=1n;")) = none := by decide +kernel
example : readJS (js (block "await using a=outside;")) = none := by decide +kernel
example : readJS (js (block "using a={ [Symbol.dispose](){log=log++;} };")) =
    none := by decide +kernel
example : readJS (js (block "using a={ [Symbol.dispose](){log=01n;} };")) =
    none := by decide +kernel
example : readJS (js (block "using a={ [Symbol.dispose](){log=x*10n;} };") "result===log") =
    none := by decide +kernel
example : readJS (js pair ++ letters "use(0n);") = none := by decide +kernel

end ECMA.Resources.ReadTests
