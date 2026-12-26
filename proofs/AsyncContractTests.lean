import AsyncContractLaws

namespace ECMA.AsyncFunctions.Contracts.Tests
open Objects Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def gap := "const d=await (x-y);if(d<0n){throw await (-d);}return await d;"
private def bad := "const d=await (x-y);if(d<0n){throw await d;}return await d;"
private def post := "x>=y && result===x-y"
private def failure := "a<b && reason===b-a"
private def rejectTS (claim : String) := "function f_rejects(a:bigint,b:bigint,reason:bigint):boolean
  {return " ++ claim ++ ";}"
private def rejectJS (claim : String) := "function f_rejects(a,b,reason){return " ++ claim ++ ";}"
private def ts (body : String) (successCase := post) (rejects := rejectTS failure) :=
  letters ("export async function f(x:bigint,y:bigint):Promise<bigint>{" ++ body ++
    "}function f_ensures(x:bigint,y:bigint,result:bigint):boolean{return " ++ successCase ++ ";}" ++ rejects)
private def js (body : String) (successCase := post) (rejects := rejectJS failure) :=
  letters ("export async function f(x,y){" ++ body ++
    "}function f_ensures(x,y,result){return " ++ successCase ++ ";}" ++ rejects)
private def large : Int := 340282366920938463463374607431768211457

set_option linter.unusedSimpArgs false in
private theorem valid : ProgramCorrect (ts gap) (js gap) := by
  apply verify
  · rfl'
  all_goals
    simp [Inputs]
    intros
    simp [Source.letters,Numeral.digit,
      File.judge, File.output, File.locals, Assertion.args, Assertion.eval, ECMA.Effect.fromSnapshot,
      ECMA.AsyncFunctions.Code.eval, ECMA.AsyncFunctions.Operand.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Comparison.eval,
      ECMA.AsyncFunctions.Exit.thenDo, ECMA.AsyncFunctions.Exit.recover, Option.any, List.lookup_cons, ECMA.Effect.put] <;> grind

example : ¬ ProgramCorrect (ts bad) (js bad) := by apply failed_at [-2,5]; rfl'
example : check (ts bad) (js bad) [5,-2] = some true := by rfl'
example : terminal (ts bad) (js bad) [-2,5] = some (.raised (-7)) := by rfl'
example (host : Promises.Host) : ∃ f n t, Corresponds (ts bad) (js bad) f ∧
    Execution (ts bad) (js bad) f [-2,5] host n t (.raised (-7)) ∧
    t.world.promises 1 = some (.rejected (.thrown (.big (-7)))) ∧
    (f.onReject = none ∨ ∃ a, f.onReject = some a ∧ a.Checks [-2,5] (-7) false) :=
  wrong_rejection (by rfl') (by rfl') _
example : terminal (ts gap) (js gap) [large,-large] = some (.returned (large+large)) := by rfl'
example : check (ts gap) (js gap) [-large,large] = some true := by rfl'
example : terminal (ts gap) (js gap) [-large,large] = some (.raised (large+large)) := by rfl'
example : check (ts gap) (js gap) [1] = none := by rfl'
example : check (ts gap) (js gap) [1,2,3] = none := by rfl'
example : check (ts gap "true" "") (js gap "true" "") [0,1] = some false := by rfl'
example : check (ts gap "true" "") (js gap "true" "") [1,0] = some true := by rfl'
example : check (ts bad "true" (rejectTS "true")) (js bad "true" (rejectJS "true")) [0,1] =
    some true := by rfl'
example : check (ts "throw y;" "false" (rejectTS "reason===b"))
    (js "throw y;" "false" (rejectJS "reason===b")) [1,2] = some true := by rfl'
example : check (ts "return y;" "result===y" (rejectTS "false"))
    (js "return y;" "result===y" (rejectJS "false")) [1,2] = some true := by rfl'
example : ¬ ProgramCorrect (ts "return y;") (js "return y;") := by apply failed_at [3,1]; rfl'
example (host : Promises.Host) : ∃ f n t, Corresponds (ts "return y;") (js "return y;") f ∧
    Execution (ts "return y;") (js "return y;") f [3,1] host n t (.returned 1) ∧
    t.world.promises 1 = some (.fulfilled (.big 1)) ∧ f.post.Checks [3,1] 1 false :=
  wrong_result (by rfl') (by rfl') _

private def recovered := "try {throw await x;} catch {return await y;} finally {await 0n;}"
private def rethrow := "try {throw await (x+y);} catch (e) {throw await e;}"
private def replace := "try {return await x;} finally {throw await y;}"
private def replaceAgain := "try {throw await x;} finally {return await y;}"
private def branch := "try {if(x<y){throw await x;} return y;} catch {return await y;}
  finally {await 0n;}"
private def atJob (body : String) (args : List Int) (jobs : Nat) :=
  (runFile (readJS (js body)) (letters "f") args {} jobs).map fun p =>
    (p.2.world.promises p.1,p.2.world.jobs.length)

example (x y : Int) : atJob recovered [x,y] 0 = some (some (.pending []),1) := by rfl'
example (x y : Int) : atJob recovered [x,y] 1 = some (some (.pending []),1) := by rfl'
example (x y : Int) : atJob recovered [x,y] 2 = some (some (.pending []),1) := by rfl'
example (x y : Int) : atJob recovered [x,y] 3 = some (some (.fulfilled (.big y)),0) := by rfl'
example (x y : Int) : atJob recovered [x,y] 4 = none := by rfl'
example (x y : Int) : atJob rethrow [x,y] 2 =
    some (some (.rejected (.thrown (.big (x+y)))),0) := by rfl'
example (x y : Int) : atJob replace [x,y] 2 = some (some (.rejected (.thrown (.big y))),0) :=
  by rfl'
example (x y : Int) : atJob replaceAgain [x,y] 2 = some (some (.fulfilled (.big y)),0) := by rfl'
example : atJob branch [7,2] 1 = some (some (.fulfilled (.big 2)),0) := by rfl'
example : atJob branch [1,2] 1 = some (some (.pending []),1) := by rfl'
example : atJob branch [1,2] 3 = some (some (.fulfilled (.big 2)),0) := by rfl'
example : atJob branch [] 0 = none := by rfl'

private def emptyTS := letters "export async function zero():Promise<bigint>{return 3n;}
  function zero_ensures(out:bigint):boolean{return out===3n;}"
private def emptyJS := letters "export async function zero(){return 3n;}
  function zero_ensures(out){return out===3n;}"
example : ProgramCorrect emptyTS emptyJS := by apply verify <;> rfl'
example : check emptyTS emptyJS [0] = none := by rfl'
example : check (ts rethrow "false" (rejectTS "reason===a+b"))
    (js rethrow "false" (rejectJS "reason===a+b")) [1,3] = some true := by rfl'
example : check (ts recovered "result===y" "") (js recovered "result===y" "") [1,3] =
    some true := by rfl'

example : readPair (ts gap) (js bad) = none := by rfl'
example : readPair (ts gap) (js gap post "") = none := by rfl'
example : readPair (ts gap post "") (js gap) = none := by rfl'
example : readPair (ts gap) (js gap post (rejectJS "true")) = none := by rfl'
example : readPair (ts gap) (ts gap) = none := by rfl'
example : readPair (js gap) (js gap) = none := by rfl'
example : readJS (js gap post (rejectJS "reason===result")) = none := by rfl'
example : readJS (js gap post "function f_rejects(a,b){return true;}") = none := by rfl'
example : readJS (js gap post "function f_rejects(a,b,b){return true;}") = none := by rfl'
example : readJS (js gap post "function g_rejects(a,b,e){return true;}") = none := by rfl'
example : readJS (js gap post "function f_throws(a,b,e){return true;}") = none := by rfl'
example : readJS (js gap post (rejectJS "a < = b")) = none := by rfl'
example : readJS (js gap ++ letters (rejectJS "true")) = none := by rfl'
example : readJS (js gap "d===result") = none := by rfl'
example : readJS (js "throw\n x;") = none := by rfl'
example : readJS (js "const y=await x;return y;") = none := by rfl'
example : readJS (js "try{return x;}catch(y){return y;}") = none := by rfl'
example : readJS (letters "export async function f(x,x){return x;}
  function f_ensures(a,b,r){return true;}") = none := by rfl'
example : readJS (letters "export async function f(x,y){return x;}
  function f_rejects(a,b,r){return true;}") = none := by rfl'
example : readJS (letters "export async function f(x,y){return x;}
  function f_ensures(a,b){return true;}") = none := by rfl'

end ECMA.AsyncFunctions.Contracts.Tests
