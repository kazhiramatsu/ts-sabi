import AsyncUsingLaws

namespace ECMA.AsyncUsing.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private structure Form where
  name : String := "use"
  method : String := "async [Symbol.asyncDispose]"
  ty : String := "AsyncDisposable"
  cleanup : String := "throw x+11n;"
  decl : String := "await using r"
  body : String := "throw x+7n;"
  latest : String := "error"
  previous : String := "suppressed"
  caught : String := "return log+newest*10n+older;"
  suffix : String := "_ensures"
  post : String := "r===11n*x+12462n"

private def text (typed : Bool) (f : Form) :=
  let int := if typed then ":bigint" else ""
  letters ("export async function " ++ f.name ++ "(x" ++ int ++ ")" ++
    (if typed then ":Promise<bigint>" else "") ++ "{let log=0n;const resource={" ++
    f.method ++ "(){log=log*10n+4n;" ++ f.cleanup ++
    "}};const item=Promise.resolve({done:false" ++ (if typed then " as const" else "") ++
    ",value:resource});const closing=Promise.reject(x+13n);const source" ++
    (if typed then ":AsyncIterable<" ++ f.ty ++ "> = " else "=") ++
    "{[Symbol.asyncIterator](){log=log*10n+1n;return{next(){log=log*10n+2n;return item;}," ++
    "return(){log=log*10n+5n;return closing;}};}};try{for await(" ++ f.decl ++
    " of source){log=log*10n+3n;" ++ f.body ++ "}}catch(e){if(e instanceof SuppressedError){" ++
    "const newest" ++ int ++ "=e." ++ f.latest ++ ";const older" ++ int ++ "=e." ++
    f.previous ++ ";" ++ f.caught ++ "}if(typeof e===\"bigint\"){return log+e;}throw e;}" ++
    "return log;}function " ++ f.name ++ f.suffix ++ "(x" ++ int ++ ",r" ++ int ++ ")" ++
    (if typed then ":boolean" else "") ++ "{return " ++ f.post ++ ";}")

private def ts := text true
private def js := text false
private def wrong : Form := {post := "r===11n*x+12426n"}
private def fallback : Form := {method := "[Symbol.dispose]",ty := "Disposable"}
private def sync : Form := {fallback with decl := "using r"}
private def forbidden (f : Form) := (readJS (js f)).isNone

set_option linter.unusedSimpArgs false in
private theorem valid : ProgramCorrect (ts {}) (js {}) := by
  apply verify
  · rfl'
  all_goals
    intros
    simp [Source.letters,Numeral.digit,File.judge,File.output,File.args,
      File.rejected, Program.reply, Program.finish, Program.reason, Program.caught,
      Program.suppressed, Program.closed, Program.disposed, Program.visited, Program.pulled,
      Program.acquired, Program.seed, Program.decided, Transfer.eval, Handler.eval, combined,
      newest, older, ECMA.AsyncIteration.input, ECMA.AsyncIteration.locals,
      ECMA.AsyncIteration.catching, ECMA.AsyncIteration.xName, ECMA.AsyncIteration.logName,
      ECMA.AsyncIteration.eName, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put] <;> grind

example (x : Int) : check (ts {}) (js {}) x = some true := program_iff.mp valid x
example : check (ts sync) (js sync) (-340282366920938463463374607431768211457) =
    some true := by decide +kernel
#guard check (ts fallback) (js fallback) 0 = some true
-- The failure, its displayed value and its kind come from the same
-- paired read. Reducing that read once also keeps kernel test cost low.
private theorem violation : check (ts wrong) (js wrong) (-2) = some false ∧
    terminal (ts wrong) (js wrong) (-2) = some 12440 ∧ rejected (ts wrong) (js wrong) (-2) = some false := by
  have witness : (readPair (ts wrong) (js wrong)).map
      (fun f => (f.judge (-2),f.output (-2),f.rejected (-2))) = some (false,12440,false) := by
    decide +kernel
  obtain ⟨f,parsed,same⟩ := Option.map_eq_some_iff.mp witness
  simpa [check,terminal,rejected,parsed] using same

example : ¬ ProgramCorrect (ts wrong) (js wrong) := failed_at (-2) violation.1
example : ∃ f, Corresponds (ts wrong) (js wrong) f ∧
    Execution (ts wrong) (js wrong) f (-2) false 12440 ∧ f.Asserts (-2) 12440 false false :=
  wrong_status violation.1 violation.2.1 violation.2.2
#guard readPair (ts {}) (js fallback) = none
example : readPair (ts fallback) (js sync) = none := by decide +kernel
example : readPair (ts {}) (js {body := "return x+7n;"}) = none := by decide +kernel
#guard readPair (ts {}) (js {cleanup := ""}) = none
#guard readPair (ts {}) (js {suffix := "_rejects"}) = none
example : forbidden {name := "SuppressedError"} := by decide +kernel
#guard forbidden {name := "Symbol"}
example : forbidden {method := "[Symbol.asyncDispose]"} := by decide +kernel
#guard forbidden {method := "async [Symbol.dispose]"}
example : forbidden {decl := "using r"} := by decide +kernel
#guard forbidden {decl := "const r"}
example : forbidden {cleanup := "throw r;"} := by decide +kernel
example : forbidden {body := "continue;"} := by decide +kernel
example : forbidden {latest := "suppressed",previous := "error"} := by decide +kernel
#guard forbidden {caught := "return e;"}
example : forbidden {post := "r===newest"} := by decide +kernel
example : readTS (ts {ty := "Disposable"}) = none := by decide +kernel
example : readJS (js {} ++ letters "use(1n);") = none := by decide +kernel

end ECMA.AsyncUsing.ReadTests
