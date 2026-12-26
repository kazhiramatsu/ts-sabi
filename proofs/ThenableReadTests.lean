import ThenableLaws

namespace ECMA.Thenables.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private structure Form where
  name : String := "use"
  proxy : Bool := true
  trap : String := "Reflect.get(obj,key,self)"
  touch : String := "reject(x-1n);resolve(x-2n);"
  later : String := "ok(x+log);fail(x);throw x;"
  after : String := "log=log*10n+4n;"
  throws : Bool := false
  suffix : String := "_ensures"
  post : String := "result===x+3142n"
  narrow : String := "v=>typeof v===\"bigint\"?v:0n"

private def text (typed : Bool) (form : Form) :=
  let int := if typed then ":bigint" else ""
  let fn := if typed then "this:Box,ok:(n:bigint)=>void,fail:(n:bigint)=>void" else "ok,fail"
  let tail := if form.throws then "throw x+log;" else
    "return function(" ++ fn ++ "){log=log*10n+2n;" ++ form.later ++ "};"
  let literal := if form.proxy then
    "new Proxy(new Box(),{get(obj,key,self){log=log*10n+3n;reject(x);return " ++ form.trap ++ ";}})"
    else "new Box()"
  letters ("export function " ++ form.name ++ "(x" ++ int ++ ")" ++
    (if typed then ":Promise<bigint>" else "") ++ "{let log=0n;const result=new Promise" ++
    (if typed then "<unknown>" else "") ++ "((resolve,reject)=>{class Box{get then(){" ++
    "log=log*10n+1n;" ++ form.touch ++ tail ++ "}}const value" ++ (if typed then ":Box" else "") ++
    "=" ++ literal ++ ";resolve(value);" ++ form.after ++ "reject(x);});return result.then(" ++
    form.narrow ++ ");}function " ++ form.name ++ form.suffix ++ "(x" ++ int ++ ",result" ++ int ++
    ")" ++ (if typed then ":boolean" else "") ++ "{return " ++ form.post ++ ";}")

private def ts := text true
private def js := text false
private def wrong : Form := {later := "fail(x+log);ok(x);throw x;"}
private def thrown : Form := {throws := true,suffix := "_rejects",post := "result===x+31n"}

set_option linter.unusedSimpArgs false in
private theorem valid : ProgramCorrect (ts {}) (js {}) ∧ ProgramCorrect (ts thrown) (js thrown) := by
  constructor <;> apply verify
  case left.parsed => rfl'
  case right.parsed => rfl'
  all_goals
    intros
    simp [Source.letters,Numeral.digit,File.judge,File.output,File.args,
      File.rejected, Exit.rejecting, Program.value, Program.finalLog, Program.resume,
      Program.during, Program.before, locals, xName, logName, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put] <;> grind

example (x : Int) : check (ts {}) (js {}) x = some true := program_iff.mp valid.1 x
example (x : Int) : check (ts thrown) (js thrown) x = some true := program_iff.mp valid.2 x
example : terminal (ts {}) (js {}) (-340282366920938463463374607431768211457) =
    some (-340282366920938463463374607431768208315) := by decide +kernel
example : ¬ ProgramCorrect (ts wrong) (js wrong) := by apply failed_at 5; decide +kernel
example : ∃ f, Corresponds (ts wrong) (js wrong) f ∧ Execution (ts wrong) (js wrong) f 5 true 3147 ∧
    f.Asserts 5 3147 true false := wrong_status (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : check (ts {proxy := false,post := "result===x+142n"})
    (js {proxy := false,post := "result===x+142n"}) 0 = some true := by decide +kernel
example : readPair (ts {}) (js wrong) = none := by decide +kernel
example : readPair (ts {}) (js {proxy := false}) = none := by decide +kernel
example : readPair (ts {}) (js {suffix := "_rejects"}) = none := by decide +kernel
example : readJS (js {name := "Promise"}) = none := by decide +kernel
example : readJS (js {name := "Proxy"}) = none := by decide +kernel
example : readJS (js {name := "Reflect"}) = none := by decide +kernel
example : readJS (js {trap := "Reflect.get(obj,key,obj)"}) = none := by decide +kernel
example : readJS (js {trap := "obj[key]"}) = none := by decide +kernel
example : readJS (js {touch := "reject(x);"}) = none := by decide +kernel
example : readJS (js {later := "ok(x+log);ok(x);throw x;"}) = none := by decide +kernel
example : readJS (js {later := "ok(external);fail(x);throw x;"}) = none := by decide +kernel
example : readJS (js {after := "log=unknown;"}) = none := by decide +kernel
example : readJS (js {narrow := "v=>v"}) = none := by decide +kernel
example : readJS (js {narrow := "v=>typeof v===\"number\"?v:0n"}) = none := by decide +kernel
example : readJS (js {narrow := "v\n=>typeof v===\"bigint\"?v:0n"}) = none := by decide +kernel
example : readJS (js {post := "result===log"}) = none := by decide +kernel
example : readJS (js {} ++ letters "use(4n);") = none := by decide +kernel

end ECMA.Thenables.ReadTests
