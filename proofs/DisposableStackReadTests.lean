import DisposableStackContract

namespace ECMA.DisposableStacks.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private structure Form where
  name : String := "use"
  mode : Resources.Method := .async
  adopted : String := "throw value;"
  destination : String := "stack.move()"
  flags : String := "!stack.disposed||moved.disposed"
  guardBody : String := "if(!moved.disposed){throw 0n;}"
  reentry : Option String := none
  deferred : String := "log=log*10n+3n;"
  second : Option String := none
  handler : String := "return log+newest*10n+older;"
  spec : String := "_ensures"
  post : String := "r===11n*x+333n"

private def text (typed : Bool) (form : Form) :=
  let int := if typed then ":bigint" else ""
  let sync := form.mode == .sync
  let keyword := if sync then "" else "async "
  let ctor := if sync then "DisposableStack" else "AsyncDisposableStack"
  let method := if form.mode == .async then "async [Symbol.asyncDispose]" else "[Symbol.dispose]"
  let dispose := if sync then "moved.dispose();" else "await moved.disposeAsync();"
  letters ("export async function " ++ form.name ++ "(x" ++ int ++ ")" ++
    (if typed then ":Promise<bigint>" else "") ++ "{let log=0n;const stack=new " ++ ctor ++
    "();stack.use({" ++ method ++ "(){log=log*10n+1n;throw x+1n;}});stack.adopt(x+2n," ++
    keyword ++ "(value)=>{log=log*10n+2n;" ++ form.adopted ++ "});const moved=" ++
    form.destination ++ ";if(" ++ form.flags ++ "){throw 0n;}moved.defer(" ++ keyword ++
    "()=>{" ++ form.guardBody ++ form.reentry.getD dispose ++ form.deferred ++ "});try{" ++
    dispose ++ "}catch(e){if(e instanceof SuppressedError){const newest" ++ int ++
    "=e.error;const older" ++ int ++ "=e.suppressed;" ++ form.handler ++
    "}if(typeof e===\"bigint\"){return log+e;}throw e;}" ++ form.second.getD dispose ++
    "return log;}function " ++ form.name ++ form.spec ++ "(x" ++ int ++ ",r" ++ int ++ ")" ++
    (if typed then ":boolean" else "") ++ "{return " ++ form.post ++ ";}")

private def ts := text true
private def js := text false
private def bad : Form := {post := "r===11n*x+342n"}
private def sync : Form := {mode := .sync}
private def fallback : Form := {mode := .fallback}
private def forbidden (f : Form) := (readJS (js f)).isNone

set_option linter.unusedSimpArgs false in
private theorem valid : ProgramCorrect (ts {}) (js {}) := by
  apply verify
  · rfl'
  all_goals
    intros
    simp [Source.letters,Numeral.digit,File.judge,File.output,File.args,
      File.rejected, Program.reply, Program.before, Program.captured, Program.afterDefer,
      Program.afterAdopt, Program.afterUse, Program.adoptFault, Program.useFault, bound,
      valueName, ECMA.AsyncUsing.Handler.eval, ECMA.AsyncUsing.combined, ECMA.AsyncUsing.newest,
      ECMA.AsyncUsing.older, ECMA.AsyncIteration.input, ECMA.AsyncIteration.locals,
      ECMA.AsyncIteration.catching, ECMA.AsyncIteration.xName, ECMA.AsyncIteration.logName,
      ECMA.AsyncIteration.eName, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put] <;> grind

example (x : Int) : check (ts {}) (js {}) x = some true := program_iff.mp valid x
example : check (ts sync) (js sync) (-340282366920938463463374607431768211457) =
    some true := by decide +kernel
example : check (ts fallback) (js fallback) 12 = some true := by decide +kernel
-- The failure, its displayed value and its kind come from the same
-- paired read. Reducing that read once also keeps kernel test cost low.
private theorem violation : check (ts bad) (js bad) (-2) = some false ∧
    terminal (ts bad) (js bad) (-2) = some 311 ∧ rejected (ts bad) (js bad) (-2) = some false := by
  have witness : (readPair (ts bad) (js bad)).map
      (fun f => (f.judge (-2),f.output (-2),f.rejected (-2))) = some (false,311,false) := by
    decide +kernel
  obtain ⟨f,parsed,same⟩ := Option.map_eq_some_iff.mp witness
  simpa [check,terminal,rejected,parsed] using same

example : ¬ ProgramCorrect (ts bad) (js bad) := failed_at (-2) violation.1
example : ∃ f, Corresponds (ts bad) (js bad) f ∧
    Execution (ts bad) (js bad) f (-2) false 311 ∧ f.Asserts (-2) 311 false false :=
  wrong_status violation.1 violation.2.1 violation.2.2
example : readPair (ts {}) (js sync) = none := by decide +kernel
#guard readPair (ts {}) (js fallback) = none
example : readPair (ts {}) (js {adopted := "throw x;"}) = none := by decide +kernel
#guard readPair (ts {}) (js {deferred := "log=log*10n+7n;"}) = none
#guard readPair (ts {}) (js {spec := "_rejects"}) = none
#guard forbidden {name := "DisposableStack"}
example : forbidden {name := "AsyncDisposableStack"} := by decide +kernel
#guard forbidden {name := "SuppressedError"}
example : forbidden {adopted := "throw missing;"} := by decide +kernel
#guard forbidden {destination := "stack"}
#guard forbidden {flags := "stack.disposed||moved.disposed"}
#guard forbidden {guardBody := ""}
#guard forbidden {reentry := some ""}
example : forbidden {reentry := some "moved.disposeAsync();"} := by decide +kernel
#guard forbidden {reentry := some "await stack.disposeAsync();"}
#guard forbidden {deferred := "log=value;"}
#guard forbidden {second := some ""}
#guard forbidden {handler := "return value;"}
example : forbidden {post := "r===log"} := by decide +kernel
example : readJS (js {} ++ letters "use(0n);") = none := by decide +kernel

end ECMA.DisposableStacks.ReadTests
