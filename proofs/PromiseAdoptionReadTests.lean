import PromiseAdoptionLaws

namespace ECMA.PromiseAdoption.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private structure Form where
  name : String := "use"
  param : String := "x"
  body : String := "Promise.resolve(x).then(y=>Promise.resolve(y+1n).then(z=>z*y+x))"
  suffix : String := "_ensures"
  post : String := "r===x*x+2n*x"

private def text (typed : Bool) (f : Form) :=
  let int := if typed then ":bigint" else ""
  letters ("export function " ++ f.name ++ "(" ++ f.param ++ int ++ ")" ++
    (if typed then ":Promise<bigint>" else "") ++ "{return " ++ f.body ++ ";}function " ++
    f.name ++ f.suffix ++ "(x" ++ int ++ ",r" ++ int ++ ")" ++
    (if typed then ":boolean" else "") ++ "{return " ++ f.post ++ ";}")

private def ts := text true
private def js := text false
private def throwing : Form :=
  {body := "Promise.resolve(x).then(y=>Promise.resolve(y+1n).then(z=>{throw z*y+x;}))"}
private def rejectedForm : Form := {throwing with suffix := "_rejects"}
private def changed : Form := {body := "Promise.resolve(x).then(y=>Promise.resolve(y+1n).then(z=>z*x+x))"}

set_option linter.unusedSimpArgs false in
private theorem valid : ProgramCorrect (ts {}) (js {}) ∧
    ProgramCorrect (ts rejectedForm) (js rejectedForm) := by
  constructor <;> apply verify
  case left.parsed => rfl'
  case right.parsed => rfl'
  all_goals
    intros
    simp [Source.letters,Numeral.digit,File.judge,File.output,File.args,
      File.result, File.rejected, File.locals, evaluate, Stage.eval, Stage.future, Stage.link,
      Handler.registration, Handler.future, Future.output, ECMA.PromiseChains.Link.eval,
      ECMA.PromiseChains.Link.ok, ECMA.PromiseChains.Link.err, ECMA.PromiseChains.Callback.apply,
      ECMA.PromiseChains.Seed.eval, ECMA.PromiseChains.Result.argument,
      ECMA.PromiseChains.ActionCode.eval, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put] <;> grind

example (x : Int) : check (ts {}) (js {}) x = some true := program_iff.mp valid.1 x
example (x : Int) : check (ts rejectedForm) (js rejectedForm) x = some true := program_iff.mp valid.2 x
example : check (ts {}) (js {}) (-340282366920938463463374607431768211457) = some true := by
  decide +kernel
-- The failure, its displayed value and its kind come from the same
-- paired read. Reducing that read once also keeps kernel test cost low.
private theorem violation : check (ts throwing) (js throwing) 2 = some false ∧
    terminal (ts throwing) (js throwing) 2 = some 8 ∧ rejected (ts throwing) (js throwing) 2 = some true := by
  have witness : (readPair (ts throwing) (js throwing)).map
      (fun f => (f.judge 2,f.output 2,f.rejected 2)) = some (false,8,true) := by
    decide +kernel
  obtain ⟨f,parsed,same⟩ := Option.map_eq_some_iff.mp witness
  simpa [check,terminal,rejected,parsed] using same

example : ¬ ProgramCorrect (ts throwing) (js throwing) := failed_at 2 violation.1
example : ∃ f, Corresponds (ts throwing) (js throwing) f ∧
    Execution (ts throwing) (js throwing) f 2 true 8 ∧ f.Asserts 2 8 true false :=
  wrong_status violation.1 violation.2.1 violation.2.2

-- Typed arrows and generic type arguments disappear, their bodies stay.
example : check (ts {body := "Promise.resolve<bigint>(x).then((y:bigint)=>Promise.resolve(y+1n).then((z:bigint)=>z*y+x))"})
    (js {}) 3 = some true := by decide +kernel
example : readPair (ts {}) (js changed) = none := by decide +kernel
example : readPair (ts {}) (js throwing) = none := by decide +kernel
#guard readPair (ts {}) (js {suffix := "_rejects"}) = none
#guard readPair (ts {}) (js {post := "r===0n"}) = none
#guard readJS (js {post := "r===y"}) = none
example : readJS (js {name := "Promise"}) = none := by decide +kernel
#guard readJS (js {param := "Promise"}) = none
example : readJS (js {} ++ letters "use(2n);") = none := by decide +kernel

private abbrev bad (body : String) := readJS (js {body}) = none

example : bad "Promise.resolve(x).then(y=>y+1n)" := by decide +kernel
#guard bad "Promise.resolve(x).then(y=>other.resolve(y))"
example : bad "Promise.resolve(x).then(Promise=>Promise.resolve(1n))" := by decide +kernel
example : bad "Promise.resolve(x).then(y=>Promise.resolve(y).then(Promise=>x))" := by decide +kernel
example : bad "Promise.resolve(x).then(y=>Promise.resolve(y).then(z=>z+hidden))" := by decide +kernel
example : bad "Promise.resolve(x).then(y=>Promise.resolve(y).then(z=>z)).then(v=>v+y)" := by
  decide +kernel
example : bad "Promise.reject(x).then(y=>Promise.resolve(missing))" := by decide +kernel
example : bad "Promise.resolve(x).then(y=>Promise.resolve(y).catch(z=>x))" := by decide +kernel
#guard bad "Promise.resolve(x).then(y=>Promise.reject(y).then(z=>x))"
example : bad "Promise.resolve(x).then(y=>Promise.resolve(y).then(z=>Promise.resolve(z)))" := by
  decide +kernel
example : bad "Promise.resolve(x).then(y=>Promise.resolve(y).then(z=>{x=0n;return z;}))" := by
  decide +kernel
example : bad "Promise.resolve(x).then(y=>{return\nPromise.resolve(y);})" := by decide +kernel
example : bad "Promise.resolve(x).then(y=>Promise.resolve(y).then(z\n=>z))" := by decide +kernel
#guard bad "Promise.resolve(x).then(y=>Promise.resolve<bigint>(y))"
#guard bad "Promise.resolve(x).then((y:bigint)=>Promise.resolve(y))"
example : bad "Promise.resolve(x).then(y=>Promise.resolve(y),undefined,undefined)" := by decide +kernel

end ECMA.PromiseAdoption.ReadTests
