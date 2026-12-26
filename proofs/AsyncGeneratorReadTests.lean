import AsyncGeneratorRead

/- Snapshots of proofs/async/async-generator.ts and its ESNext output.
   The differential runner also checks a fresh tsc-rs compilation. -/
namespace ECMA.AsyncGenerators.ReadTests
open Objects Source
open Generators (File Reply)
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def source := letters
  "export async function* stream(x: bigint): AsyncGenerator<bigint, bigint, bigint> {
    try {
        const sent = yield await (x * 2n);
        if (sent) {
            yield await sent;
        }
        return await (x + 1n);
    } finally {
        yield -x;
    }
}
"

def emitted := letters
  "export async function* stream(x) {
    try {
        const sent = yield await (x * 2n);
        if (sent) {
            yield await sent;
        }
        return await (x + 1n);
    }
    finally {
        yield -x;
    }
}
"

def stream : File :=
  ⟨letters "stream", letters "x",
    .protect
      (.receive (letters "sent") (.awaited (.bigint (.mul .input (.big 2))))
        (.branch .received (.emit (.awaited .received) .done) .done
          (.ret (.awaited (.bigint (.add .input (.big 1)))))))
      (.emit (.bigint (.neg .input)) .done) .done⟩

theorem pair : Corresponds source emitted stream := ⟨by rfl', by rfl'⟩

theorem correct : ProgramCorrect source emitted := pair.correct

def ask : Command := .request (.next .undef)
def collect (reading : Option File) (x : Int) (cmds : List Command) : Option (List Reply) :=
  (runFile reading (letters "stream") x cmds).map fun s => s.history.map Response.reply

def yielded (n : Int) : Reply := .ok ⟨.big n,false⟩
def returned (n : Int) : Reply := .ok ⟨.big n,true⟩

-- Await inside yield requires two resumptions, even on primitive input.
theorem first_wait (x : Int) : collect (readJS emitted) x [ask,.job] = some [] := by
  rw [pair.2]
  rfl'

theorem first_value (x : Int) :
    collect (readTS source) x [ask,.job,.job] = some [yielded (x * 2)] := by
  rw [pair.1]
  rfl'

theorem interrupted_return (x value : Int) :
    collect (readJS emitted) x [ask,.request (.return (.big value)),ask,.job,.job,.job,.job] =
      some [yielded (x * 2),yielded (-x),returned value] := by
  rw [pair.2]
  rfl'

theorem interrupted_throw (x value : Int) :
    collect (readJS emitted) x [ask,.request (.throw (.big value)),ask,.job,.job,.job] =
      some [yielded (x * 2),yielded (-x),.error (.thrown (.big value))] := by
  rw [pair.2]
  rfl'

theorem zero_branch (x : Int) :
    collect (readTS source) x [ask,.request (.next (.big 0)),ask,.job,.job,.job,.job,.job] =
      some [yielded (x * 2),yielded (-x),returned (x + 1)] := by
  rw [pair.1]
  rfl'

theorem sent_branch (x : Int) :
    collect (readJS emitted) x
      [ask,.request (.next (.big 7)),ask,ask,.job,.job,.job,.job,.job,.job,.job] =
      some [yielded (x * 2),yielded 7,yielded (-x),returned (x + 1)] := by
  rw [pair.2]
  rfl'

private def js (body : String) :=
  letters "export async function* stream(x) {" ++ letters body ++ letters "}"

-- A removed await can change job ordering even when results coincide.
private def shortened := js
  "try { const sent = yield x * 2n; if (sent) { yield await sent; }
    return await (x + 1n); } finally { yield -x; }"

theorem removed_await (x : Int) :
    collect (readJS shortened) x [ask,.job] = some [yielded (x * 2)] := by rfl'

theorem mismatch : ¬ ProgramCorrect source shortened := by
  rintro ⟨other,⟨ts,target⟩,_⟩
  obtain rfl := Option.some.inj (ts.symm.trans pair.1)
  have changed : readJS shortened ≠ some stream := by decide +kernel
  exact changed target

theorem return_yield (x value : Int) :
    collect (readJS (js "return yield await x;")) x
      [ask,.request (.next (.big value)),.job,.job,.job] =
      some [yielded x,returned value] := by rfl'

theorem throw_await (x : Int) :
    collect (readJS (js "throw await (x * 3n);")) x [ask,.job] =
      some [.error (.thrown (.big (x * 3)))] := by rfl'

example : readJS source = none := by rfl'
example : readTS emitted = none := by rfl'
example : readTS (letters "export async function* f(x: bigint): Generator<bigint,bigint,bigint> {
  return x; }") = none := by rfl'
example : readJS (letters "export function* f(x) { return x; }") = none := by rfl'
example : readJS (letters "export async function f(x) { return x; }") = none := by rfl'
example : readJS (letters "export async\nfunction* f(x) { return x; }") = none := by rfl'
example : readJS (js "yield\nawait x; return x;") = none := by rfl'
example : readJS (js "return\nawait x;") = none := by rfl'
example : readJS (js "throw\nawait x;") = none := by rfl'
example : readJS (js "return await x + 1n;") = none := by rfl'
example : readJS (js "return await unknown;") = none := by rfl'
example : readJS (js "const x = yield await x; return x;") = none := by rfl'
example : readJS (js "yield* x; return x;") = none := by rfl'
example : readJS (emitted ++ letters "stream(1n);") = none := by rfl'

end ECMA.AsyncGenerators.ReadTests
