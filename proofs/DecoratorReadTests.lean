import DecoratorLaws

namespace ECMA.Decorators.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private structure Form where
  c : String := "c"
  t : String := "context"
  method : String := "value.call(this)+1n"
  slot : String := "v*2n"
  setter : String := "this,v+4n"
  member : String := "@a accessor amount=x;"
  post : String := "result===x*2n+135n"

private def text (typed : Bool) (form : Form) :=
  let int := if typed then ":bigint" else ""
  let par := if typed then "this:Box" else ""
  let plain := "(value,context)"
  let c := if typed then "(value:Function,context:ClassDecoratorContext)" else plain
  let m := if typed then
    "(value:(this:Box)=>bigint,context:ClassMethodDecoratorContext<Box,(this:Box)=>bigint>)"
    else plain
  let a := if typed then
    "(value:ClassAccessorDecoratorTarget<Box,bigint>,context:ClassAccessorDecoratorContext<Box,bigint>)"
    else plain
  let write := fun (n : String) =>
    form.t ++ ".addInitializer(function(){log=log*10n+" ++ n ++ "n;});"
  letters ("export function use(x" ++ int ++ ")" ++ int ++ "{let log=0n;function " ++ form.c ++ c ++
    "{" ++ write "1" ++ "}function m" ++ m ++ "{" ++ write "2" ++ "return function(" ++ par ++
    "){return " ++ form.method ++ ";};}function a" ++ a ++ "{" ++ write "3" ++ "return{init(v" ++
    int ++ "){return " ++ form.slot ++ ";},get(" ++ par ++ "){return value.get.call(this)+3n;}," ++
    "set(" ++ (if typed then "this:Box," else "") ++ "v" ++ int ++ "){value.set.call(" ++ form.setter ++
    ");}};}@" ++ form.c ++ " class Box{@m read()" ++ int ++ "{return this.amount;}" ++ form.member ++
    "}const box=new Box();box.amount=box.read();return box.read()+log;}function use_ensures(x" ++ int ++
    ",result" ++ int ++ ")" ++ (if typed then ":boolean" else "") ++ "{return " ++ form.post ++ ";}")

private def ts := text true
private def js := text false
private def bad : Form := {post := "result===x+135n"}

set_option linter.unusedSimpArgs false in
private theorem valid : ProgramCorrect (ts {}) (js {}) := by
  apply verify
  · rfl'
  all_goals
    intros
    simp [Source.letters,Numeral.digit,File.judge,File.output,File.args,
      Plan.answer, Plan.assigned, Plan.read, Plan.initial, Plan.log, Program.plan,
      Accessor.start, Accessor.get, Accessor.set, Method.adjust, transform, adjust, scope,
      xName, vName, logName, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put] <;> grind

example (x : Int) : check (ts {}) (js {}) x = some true := program_iff.mp valid x
example : terminal (ts {}) (js {}) (-340282366920938463463374607431768211457) =
    some (-680564733841876926926749214863536422779) := by decide +kernel
example : check (ts bad) (js bad) 0 = some true := by decide +kernel
example : ¬ ProgramCorrect (ts bad) (js bad) := by apply failed_at (-2); decide +kernel
example : ∃ f, Corresponds (ts bad) (js bad) f ∧ Execution (ts bad) (js bad) f (-2) 131 ∧
    f.Asserts (-2) 131 false := wrong_result (by decide +kernel) (by decide +kernel)

-- Every declaration must be present in each text. Out-of-scope
-- callbacks, changed receivers and active code after the module fail.
example : readPair (ts {}) (js bad) = none := by decide +kernel
example : readPair (ts {}) (js {slot := "v*3n"}) = none := by decide +kernel
example : readPair (ts {}) (js {method := "value.call(this)+2n"}) = none := by decide +kernel
example : readJS (ts {}) = none := by decide +kernel
example : readTS (js {}) = none := by decide +kernel
example : readJS (js {c := "x"}) = none := by decide +kernel
example : readJS (js {c := "m"}) = none := by decide +kernel
example : readJS (js {t := "foreign"}) = none := by decide +kernel
example : readJS (js {method := "value()+1n"}) = none := by decide +kernel
example : readJS (js {method := "value.call(box)+1n"}) = none := by decide +kernel
example : readJS (js {method := "value.call(this)+missing"}) = none := by decide +kernel
example : readJS (js {slot := "log"}) = none := by decide +kernel
example : readJS (js {setter := "value,v"}) = none := by decide +kernel
example : readJS (js {member := "accessor amount=x;"}) = none := by decide +kernel
example : readJS (js {member := "@m accessor amount=x;"}) = none := by decide +kernel
example : readJS (js {member := "@a accessor\namount=x;"}) = none := by decide +kernel
example : readJS (js {member := "@a static accessor amount=x;"}) = none := by decide +kernel
example : readJS (js {post := "result===log"}) = none := by decide +kernel
example : readJS (js {} ++ letters "use(5n);") = none := by decide +kernel

end ECMA.Decorators.ReadTests
