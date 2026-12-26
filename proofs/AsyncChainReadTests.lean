import AsyncChainRead

namespace ECMA.AsyncChains.ReadTests
open Objects Source
open PromiseChains (Seed Stage Link Callback Cleanup ActionCode)
open AsyncFunctions (Arithmetic Condition Comparison)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

private def ts (body : String) (post := "result === x + 1n") := letters
  ("export async function use(x: bigint): Promise<bigint> {" ++ body ++
   "} function use_ensures(x: bigint, result: bigint): boolean { return " ++ post ++ "; }")
private def js (body : String) (post := "result === x + 1n") := letters
  ("export async function use(x) {" ++ body ++
   "} function use_ensures(x, result) { return " ++ post ++ "; }")

private def absolute (waitToken : String) := "try { return " ++ waitToken ++
  "Promise.resolve(x).then(y => { if (y < 0n) { throw -y; } return y; }).finally(() => {});" ++
  "} catch { return -x; } finally {}"
private def sign := "x < 0n ? result === -x : result === x"
private def awaited := absolute "await "
private def bare := absolute ""

private theorem positive : ProgramCorrect (ts awaited sign) (js awaited sign) := by
  apply verify
  · rfl'
  · intro x
    simp [Source.letters,Numeral.digit,File.judge,File.output,File.locals,File.args,
      Control.eval,Control.restore,Control.recover_success,Control.recover_failure,
      Control.recover_branch,Seed.eval,PromiseChains.Sequence.eval,Stage.eval,Cleanup.eval,Cleanup.restore_empty,
      Link.eval_success,Link.ok,Callback.apply,ActionCode.eval,Arithmetic.eval,Condition.eval,
      Comparison.eval,Effect.put]
    grind

example (x : Int) : check (ts awaited sign) (js awaited sign) x = some true :=
  program_iff.mp positive x
example : ¬ ProgramCorrect (ts bare sign) (js bare sign) := by apply failed_at (-1); rfl'
example : check (ts bare sign) (js bare sign) 2 = some true := by rfl'

private def caught := "try { return await Promise.reject(x); } catch { return x + 1n; }"
private def missed := "try { return Promise.reject(x); } catch { return x + 1n; }"
private def overriding := "try { return await Promise.reject(x); } catch { throw -x; }" ++
  " finally { return x + 1n; }"
private def throwing := "try { return await Promise.resolve(x + 1n); } finally { throw -x; }"

example : ProgramCorrect (ts caught) (js caught) := by
  apply verify
  · rfl'
  · intro x
    simp [Source.letters,Numeral.digit,File.judge,File.output,File.locals,File.args,Control.eval,Control.restore,
      Control.recover_failure,Seed.eval,PromiseChains.Sequence.eval,ActionCode.eval,Arithmetic.eval,Condition.eval,
      Comparison.eval,Effect.put]

example : ¬ ProgramCorrect (ts missed) (js missed) := by
  apply failed_at (-340282366920938463463374607431768211457)
  rfl'

example : ProgramCorrect (ts overriding) (js overriding) := by
  apply verify
  · rfl'
  · intro x
    simp [Source.letters,Numeral.digit,File.judge,File.output,File.locals,File.args,Control.eval,Control.restore,
      ActionCode.eval,Arithmetic.eval,Condition.eval,Comparison.eval,Effect.put]

example : ¬ ProgramCorrect (ts throwing) (js throwing) := by apply failed_at 0; rfl'

private def catchChain :=
  "try { return await Promise.reject(x).catch(e => e + 1n).finally(() => {}); } catch { throw x; }"
example : ProgramCorrect (ts catchChain) (js catchChain) := by
  apply verify
  · rfl'
  · intro x
    simp [Numeral.digit,File.judge,File.output,File.locals,File.args,Control.eval,Control.restore,
      Control.recover_success,Seed.eval,PromiseChains.Sequence.eval,Stage.eval,Cleanup.eval,Cleanup.restore_empty,
      Link.eval_failure,Link.err,Callback.apply,ActionCode.eval,Arithmetic.eval,Condition.eval,
      Comparison.eval,Effect.put]

private def status (body : String) (x : Int) :=
  (runFile (readJS (js body)) (letters "use") x).map fun r =>
    (r.final.world.promises r.target,r.depths)
private def events (body : String) (x : Int) :=
  (runFile (readJS (js body)) (letters "use") x).map fun r => r.final.world.events
private def ok (n : Int) : Promises.Outcome := .ok (.big n)
private def fail (n : Int) : Promises.Outcome := .error (.thrown (.big n))

-- A resolved seed takes one await job or two adoption jobs. A pending
-- chain puts the native thenable job immediately behind its first link.
example : status caught 3 = some (some (.fulfilled (.big 4)),[1]) := by rfl'
example : status missed 3 = some (some (.rejected (.thrown (.big 3))),[1,1]) := by rfl'
example : events caught 3 = some [.settle 1 (fail 3), .settle 4 (ok 4)] := by rfl'
example : events missed 3 = some [.settle 1 (fail 3),.getThen 1,.callThen 1 0 ⟨4,2⟩,
    .settle 4 (fail 3)] := by rfl'
example : status throwing 7 = some (some (.rejected (.thrown (.big (-7)))),[1]) := by rfl'
example : status awaited (-3) = some (some (.fulfilled (.big 3)),[1,1,2,1,1,1]) := by rfl'
example : status bare (-3) = some (some (.rejected (.thrown (.big 3))),[2,2,1,2,1,1,1]) := by rfl'
example : status "return await Promise.resolve(x).finally(() => { throw -x; });" 42 =
    some (some (.rejected (.thrown (.big (-42)))),[1,1]) := by rfl'
example : status "return Promise.resolve(x).then(y => -y).catch(e => x);" 2 =
    some (some (.fulfilled (.big (-2))),[2,2,1,1]) := by rfl'
example : status "return Promise.reject(x).then(undefined, e => -e);" 3 =
    some (some (.fulfilled (.big (-3))),[2,1,1]) := by rfl'
example : status "return await Promise.reject(x).finally(() => 7n).catch(e => e);" (-1) =
    some (some (.fulfilled (.big (-1))),[1,2,1,1,1,1]) := by rfl'
example : status "return await Promise.resolve(x).finally(() => {}).finally(() => {});" 9 =
    some (some (.fulfilled (.big 9)),[1,2,1,1,1,2,1,1,1]) := by rfl'

private def typed :=
  "return await Promise.resolve<bigint>(x).then((y: bigint) => { const z: bigint = y + 1n; return z; });"
private def erased :=
  "return await Promise.resolve(x).then((y) => { const z = y + 1n; return z; });"
example : check (ts typed) (js erased) 340282366920938463463374607431768211457 = some true := by rfl'
example : readPair (ts awaited sign) (js bare sign) = none := by rfl'
example : readPair (ts caught) (js missed) = none := by rfl'
example : readPair (ts caught) (js caught "true") = none := by rfl'
example : readPair (ts caught) (js "try { return await Promise.reject(x); } catch { return x; }") =
    none := by rfl'
example : readPair (ts typed) (js typed) = none := by rfl'
example : readTS (ts "return await Promise.resolve(x);" "other === x") = none := by rfl'
example : readJS (js "try { return Promise.reject(x); } finally { return x; }") = none := by rfl'
example : readJS (js "return Promise.resolve(x).finally(() => {});") = none := by rfl'
example : readJS (js "try { return await Promise.reject(x); }") = none := by rfl'
example : readJS (js "try { return await Promise.reject(x); } catch (e) { return e; }") =
    none := by rfl'
example : readJS (js "try { return await Promise.reject(x); } catch { return other; }") =
    none := by rfl'
example : readJS (js "return await x;") = none := by rfl'
example : readJS (js "return await Promise.resolve(x) + 1n;") = none := by rfl'
example : readJS (js "return await Promise.resolve(x).then(async y => y);") = none := by rfl'
example : readJS (js "return await Promise.resolve(x).then(y => Promise.resolve(y));") = none := by rfl'
example : readJS (js "return await Promise.resolve(x).then(y
  => y);") = none := by rfl'
example : readJS (js "return
  await Promise.resolve(x);") = none := by rfl'
example : readJS (js "const Promise = x; return await Promise.resolve(x);") = none := by rfl'
example : readJS (js "return await Promise.resolve(x); throw x;") = none := by rfl'
example : readJS (js "return await Promise.resolve(x / 0n);") = none := by rfl'
example : readJS (js "return await Promise.resolve(x).finally(() => { x++; });") = none := by rfl'
example : readJS (js "return await Promise.resolve(x);" ++ letters "export function bad() {}") =
    none := by rfl'
example : readJS (letters "export async function use(Promise) { return await Promise.resolve(1n); }
function use_ensures(x,r) { return true; }") = none := by rfl'
example : readJS (letters "export async function Promise(x) { return await Promise.resolve(x); }
function Promise_ensures(x,r) { return true; }") = none := by rfl'

end ECMA.AsyncChains.ReadTests
