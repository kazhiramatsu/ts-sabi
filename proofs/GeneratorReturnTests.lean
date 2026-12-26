import GeneratorReturnLaws
import AsyncGeneratorReturnLaws

namespace ECMA.Generators.Returns.Tests
open Objects Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def post := "result === sent"
private def direct := "const y = yield x; return y;"
private def wrong := "const y = yield x; return x;"
private def cleaned := "const y = yield x; try { return y; } finally { yield y; }"
private def waited := "const y = yield await x; return y;"
private def wrongAsync := "const y = yield await x; return x;"
private def cleanedAsync := "const y = yield await x; try { return await y; } finally {yield await y;}"
private def branch := "const y = yield x; if (y) {return y;} else {return x;}"
private def whenSent := "sent !== 0n ? result === sent : result === x"

private def ts (body : String) (claim := post) (modifier := "") (kind := "Generator")
    (next := "bigint") := letters ("export " ++ modifier ++ "function* use(x: bigint): " ++
      kind ++ "<bigint,bigint," ++ next ++ "> {" ++ body ++
      "} function use_returns(x: bigint,sent: bigint,result: bigint):boolean {return " ++ claim ++ ";}")
private def js (body : String) (claim := post) (modifier := "") :=
  letters ("export " ++ modifier ++ "function* use(x) {" ++ body ++
    "} function use_returns(x,sent,result) {return " ++ claim ++ ";}")
private def ats (body : String) (claim := post) := ts body claim "async " "AsyncGenerator"
private def ajs (body : String) (claim := post) := js body claim "async "

private def large : Int := 340282366920938463463374607431768211457
private def heap : Heap := fun _ => {}
private def seed : Val := .prim (.sym 17)
private def result (n : Int) : Reply := .ok ⟨.big n,true⟩
private def response (body : String) (x : Int) (qs : List Generators.Request) :=
  (runFile (readJS (js body)) (letters "use") x heap qs).map Batch.replies

set_option linter.unusedSimpArgs false in
private theorem sync : ProgramCorrect (ts cleaned) (js cleaned) := by
  apply verify
  · rfl'
  all_goals
    intros
    simp [Source.letters,Numeral.digit,
      ECMA.Generators.Returns.File.judge, ECMA.Generators.Returns.File.tests,
      ECMA.Generators.Returns.File.output, ECMA.Generators.Returns.File.args,
      ECMA.Generators.Returns.summarize, ECMA.Generators.Returns.collect, ECMA.Generators.Returns.Trace.push,
      ECMA.Generators.Code.body, ECMA.Generators.Operand.eval, ECMA.Generators.Arithmetic.eval,
      ECMA.Generators.Body.yield, ECMA.Generators.Body.done, ECMA.Generators.Body.ret, ECMA.Generators.Body.raise,
      ECMA.Generators.Body.branch, ECMA.Generators.Body.followedBy, ECMA.Generators.Body.tryFinally,
      ECMA.Generators.Body.restore, ECMA.Generators.Body.bindExit,
      ECMA.Objects.Val.big, ECMA.Objects.Val.undef, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval, Source.Item.named, Option.any, ECMA.Effect.put] <;> grind

set_option linter.unusedSimpArgs false in
private theorem scheduled : AsyncGenerators.Returns.ProgramCorrect (ats cleanedAsync)
    (ajs cleanedAsync) := by
  apply AsyncGenerators.Returns.verify
  · rfl'
  all_goals
    intros
    simp [Source.letters,Numeral.digit,
      ECMA.Generators.Returns.File.judge, ECMA.Generators.Returns.File.tests,
      ECMA.Generators.Returns.File.output, ECMA.Generators.Returns.File.args,
      ECMA.Generators.Returns.summarize, ECMA.Generators.Returns.collect, ECMA.Generators.Returns.Trace.push,
      ECMA.Generators.Code.body, ECMA.Generators.Operand.eval, ECMA.Generators.Arithmetic.eval,
      ECMA.Generators.Body.yield, ECMA.Generators.Body.done, ECMA.Generators.Body.ret, ECMA.Generators.Body.raise,
      ECMA.Generators.Body.branch, ECMA.Generators.Body.followedBy, ECMA.Generators.Body.tryFinally,
      ECMA.Generators.Body.restore, ECMA.Generators.Body.bindExit,
      ECMA.Objects.Val.big, ECMA.Objects.Val.undef, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval, Source.Item.named, Option.any, ECMA.Effect.put] <;> grind

example (x sent : Int) : check (ts cleaned) (js cleaned) x sent = some true :=
  program_iff.mp sync _ _
example (x sent : Int) : AsyncGenerators.Returns.check (ats cleanedAsync) (ajs cleanedAsync) x sent =
    some true := AsyncGenerators.Returns.program_iff.mp scheduled _ _
example : check (ts direct) (js direct) (-large) large = some true := by rfl'
example : AsyncGenerators.Returns.check (ats waited) (ajs waited) large (-large) = some true := by rfl'
example : check (ts wrong) (js wrong) 5 5 = some true := by rfl'
example : ¬ ProgramCorrect (ts wrong) (js wrong) := by apply failed_at (-2) 5; rfl'
example : ¬ AsyncGenerators.Returns.ProgramCorrect (ats wrongAsync) (ajs wrongAsync) :=
  by apply AsyncGenerators.Returns.failed_at (-2) 5; rfl'
example : ∃ f values, Corresponds (ts wrong) (js wrong) f ∧ values ≠ [] ∧
    Execution (ts wrong) (js wrong) f (-2) heap (probe 5 values)
      (values.map yielded ++ [result (-2)]) .completed ∧
    Effect.Evaluates f.labels [] (f.args (-2) 5 (-2)) f.post.expr (.ok (.bool false)) :=
  wrong_result (by rfl') (by rfl') _
example : ∃ f values t, AsyncGenerators.Returns.Corresponds (ats wrongAsync) (ajs wrongAsync) f ∧
    values ≠ [] ∧ AsyncGenerators.Returns.Drained (ats wrongAsync) (ajs wrongAsync) f (-2)
      (AsyncGenerators.Returns.probes 5 values) t ∧ t.phase = .completed ∧
    t.history.map AsyncGenerators.Response.reply = values.map yielded ++ [result (-2)] ∧
    AsyncGenerators.Returns.DeliveredLast t (result (-2)) ∧
    Effect.Evaluates f.labels [] (f.args (-2) 5 (-2)) f.post.expr (.ok (.bool false)) :=
  AsyncGenerators.Returns.wrong_result (by rfl') (by rfl')
example (x sent : Int) : response direct x [.next seed,.next (.big sent)] =
    some [yielded (.big x),result sent] := by rfl'
example (x sent : Int) : response "return yield x;" x [.next seed,.next (.big sent)] =
    some [yielded (.big x),result sent] := by rfl'
example (x sent : Int) : response cleaned x [.next seed,.next (.big sent),.next (.ref 125),.next seed] =
    some [yielded (.big x),yielded (.big sent),result sent,.ok ⟨.undef,true⟩] := by rfl'
example (x sent : Int) : response cleaned x [.next seed,.next (.big sent),.return (.big 7)] =
    some [yielded (.big x),yielded (.big sent),result 7] := by rfl'
example (x sent : Int) : response cleaned x [.next seed,.next (.big sent),.throw (.big 3)] =
    some [yielded (.big x),yielded (.big sent),.error (.thrown (.big 3))] := by rfl'

private def overrides := "const y=yield x;try{return y;}finally{yield x;return 3n;}"
private def rejects := "const y=yield x;try{return x;}finally{yield y;throw y;}"
private def handles := "const y=yield x;try{throw x;}finally{yield x;return y;}"
example : terminal (ts overrides) (js overrides) 2 9 = some (result 3) := by rfl'
example : check (ts overrides) (js overrides) 2 9 = some false := by rfl'
example : terminal (ts rejects) (js rejects) 2 9 = some (.error (.thrown (.big 9))) := by rfl'
example : AsyncGenerators.Returns.terminal (ats rejects) (ajs rejects) 2 9 =
    some (.error (.thrown (.big 9))) := by rfl'
example : AsyncGenerators.Returns.check (ats rejects "true") (ajs rejects "true") 2 9 =
    some false := by rfl'
example : check (ts handles) (js handles) 2 9 = some true := by rfl'
example : check (ts branch whenSent) (js branch whenSent) 7 0 = some true := by rfl'
example : check (ts branch whenSent) (js branch whenSent) 7 (-1) = some true := by rfl'
example : check (ts branch) (js branch) 7 0 = some false := by rfl'
example : check (ts "yield x;return x;" "result===x") (js "yield x;return x;" "result===x")
    large (-large) = some true := by rfl'

private def cmds := [AsyncGenerators.Command.request (.next seed),.request (.next (.big 4))]
private def state (n : Nat) := AsyncGenerators.Returns.runFile
  (AsyncGenerators.Returns.readJS (ajs waited)) (letters "use") 3 (cmds ++ List.replicate n .job)
example : (state 0).map (fun t => (t.history.length,t.phase.queue.length)) = some (0,2) := by rfl'
example : (state 1).map (fun t => (t.history.length,t.phase.queue.length)) = some (0,2) := by rfl'
example : (state 2).map (fun t => (t.history.length,t.phase.queue.length)) = some (1,1) := by rfl'
example : (state 3).map (fun t => t.history.map AsyncGenerators.Response.reply) =
    some [yielded (.big 3),result 4] := by rfl'
example : state 4 = none := by rfl'

example : readPair (ts direct) (js wrong) = none := by rfl'
example : readPair (ts direct) (js direct "true") = none := by rfl'
example : readPair (ats direct) (ajs direct) = none := by rfl'
example : AsyncGenerators.Returns.readPair (ts direct) (js direct) = none := by rfl'
example : AsyncGenerators.Returns.readPair (ats waited) (ajs direct) = none := by rfl'
example : AsyncGenerators.Returns.readPair (ats direct) (js direct) = none := by rfl'
example : readJS (js "return x;") = none := by rfl'
example : readJS (js "const y=yield x;return yield y;") = none := by rfl'
example : readJS (js "yield x;const y=yield x;return y;") = none := by rfl'
example : readJS (js waited) = none := by rfl'
example : readJS (js "const y=yield\nx;return y;") = none := by rfl'
example : readJS (js direct "result===outside") = none := by rfl'
example : readTS (ts direct post "" "Generator" "undefined") = none := by rfl'
example : readTS (ts direct post "" "AsyncGenerator") = none := by rfl'
example : readJS (letters "export function* use(x){return yield x;}") = none := by rfl'
example : readJS (letters "export function* use(x){return yield x;}
  function use_returns(x,x,result){return true;}") = none := by rfl'
example : readJS (letters "export function* use(x){return yield x;}
  function use_yields(x,sent,result){return true;}") = none := by rfl'
example : readJS (js direct ++ letters "use(1n);") = none := by rfl'

end ECMA.Generators.Returns.Tests
