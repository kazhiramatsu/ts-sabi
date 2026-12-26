import AsyncIterationLaws

namespace ECMA.AsyncIteration.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private structure Form where
  name : String := "use"
  pull : String := ""
  closing : String := "Promise.reject(x+5n)"
  key : String := "Symbol.asyncIterator"
  next : String := "item"
  last : String := "closing"
  write : String := "log*10n+4n"
  transfer : String := "throw y;"
  catchBody : String := "throw e+log;"
  suffix : String := "_rejects"
  post : String := "r===x+1235n"

private def text (typed : Bool) (form : Form) :=
  let int := if typed then ":bigint" else ""
  let pull := if form.pull.isEmpty then
    "Promise.resolve({done:false" ++ (if typed then " as const" else "") ++ ",value:x+1n})"
    else form.pull
  letters ("export async function " ++ form.name ++ "(x" ++ int ++ ")" ++
    (if typed then ":Promise<bigint>" else "") ++
    "{let log=0n;const item=" ++ pull ++ ";const closing=" ++ form.closing ++ ";const source" ++
    (if typed then ":AsyncIterable<bigint> = " else "=") ++ "{[" ++ form.key ++
    "](){log=log*10n+1n;return{next(){log=log*10n+2n;return " ++ form.next ++
    ";},return(){log=" ++ form.write ++ ";return " ++ form.last ++
    ";}};}};try{for await(const y of source){log=log*10n+3n;" ++ form.transfer ++
    "}}catch(e){if(typeof e===\"bigint\"){" ++ form.catchBody ++ "}throw e;}return log;}" ++
    "function " ++ form.name ++ form.suffix ++ "(x" ++ int ++ ",r" ++ int ++ ")" ++
    (if typed then ":boolean" else "") ++ "{return " ++ form.post ++ ";}")

private def ts := text true
private def js := text false
private def bad : Form := {transfer := "return y;"}
private def recovered : Form :=
  {transfer := "break;",catchBody := "return e+log;",suffix := "_ensures",post := "r===x+1239n"}

set_option linter.unusedSimpArgs false in
private theorem valid : ProgramCorrect (ts {}) (js {}) ∧
    ProgramCorrect (ts recovered) (js recovered) := by
  constructor <;> apply verify
  case left.parsed => rfl'
  case right.parsed => rfl'
  all_goals
    intros
    simp [Source.letters,Numeral.digit,File.judge,File.output,File.args,
      File.rejected, Program.reply, Program.after, Program.caught, Program.resolveClose,
      Program.closed, Program.visited, Program.pulled, Program.acquired, Program.seed,
      Program.decided, Program.choice, Transfer.eval, input, locals, visiting, catching,
      xName, yName, logName, eName, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put] <;> grind

example (x : Int) : check (ts {}) (js {}) x = some true := program_iff.mp valid.1 x
example (x : Int) : check (ts recovered) (js recovered) x = some true := program_iff.mp valid.2 x
-- The failure, its displayed value and its kind come from the same
-- paired read. Reducing that read once also keeps kernel test cost low.
private theorem violation : check (ts bad) (js bad) 1 = some false ∧
    terminal (ts bad) (js bad) 1 = some 1240 ∧ rejected (ts bad) (js bad) 1 = some true := by
  have witness : (readPair (ts bad) (js bad)).map
      (fun f => (f.judge 1,f.output 1,f.rejected 1)) = some (false,1240,true) := by
    decide +kernel
  obtain ⟨f,parsed,same⟩ := Option.map_eq_some_iff.mp witness
  simpa [check,terminal,rejected,parsed] using same

example : ¬ ProgramCorrect (ts bad) (js bad) := failed_at 1 violation.1
example : ∃ f, Corresponds (ts bad) (js bad) f ∧
    Execution (ts bad) (js bad) f 1 true 1240 ∧ f.Asserts 1 1240 true false :=
  wrong_status violation.1 violation.2.1 violation.2.2
example : readPair (ts {}) (js bad) = none := by decide +kernel
#guard readPair (ts {}) (js {write := "log*10n+5n"}) = none
example : readPair (ts {}) (js {closing := "Promise.reject(x+6n)"}) = none := by decide +kernel
#guard readPair (ts {}) (js {suffix := "_ensures"}) = none
#guard readPair (ts {}) (js {post := "r===1235n"}) = none
example : readJS (js {name := "Promise"}) = none := by decide +kernel
#guard readJS (js {name := "Symbol"}) = none
example : readJS (js {pull := "Promise.reject(x)"}) = none := by decide +kernel
#guard readJS (js {pull := "Promise.resolve({done:true,value:0n})"}) = none
example : readJS (js {closing := "Promise.resolve({done:false,value:0n})"}) = none := by decide +kernel
example : readJS (js {key := "Symbol.iterator"}) = none := by decide +kernel
example : readJS (js {next := "closing"}) = none := by decide +kernel
#guard readJS (js {last := "item"}) = none
#guard readJS (js {write := "y+log"}) = none
example : readJS (js {transfer := "continue;"}) = none := by decide +kernel
#guard readJS (js {transfer := "if(y>0n){break;}"}) = none
example : readJS (js {transfer := "throw\ny;"}) = none := by decide +kernel
example : readTS (ts {transfer := "if(y> =0n){break;}throw y;"}) = none := by decide +kernel
example : readJS (js {catchBody := "return y;"}) = none := by decide +kernel
#guard readJS (js {post := "r===log"}) = none
example : readJS (js {} ++ letters "use(0n);") = none := by decide +kernel

end ECMA.AsyncIteration.ReadTests
