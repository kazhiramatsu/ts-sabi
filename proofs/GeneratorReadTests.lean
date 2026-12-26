import GeneratorRead

/- Literal snapshots of proofs/async/generator.ts and its ESNext output.
   The differential runner also passes freshly compiled texts to readTS
   and readJS at execution time. -/
namespace ECMA.Generators.ReadTests
open Source Objects
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def source := letters
  "export function* stream(x: bigint): Generator<bigint, bigint, bigint> {
    try {
        const sent = yield x;
        if (sent) {
            yield sent;
        }
        return x + 1n;
    } finally {
        yield -x;
    }
}
"

def emitted := letters
  "export function* stream(x) {
    try {
        const sent = yield x;
        if (sent) {
            yield sent;
        }
        return x + 1n;
    }
    finally {
        yield -x;
    }
}
"

def stream : File :=
  ⟨letters "stream", letters "x",
    .protect
      (.receive (letters "sent") (.bigint .input)
        (.branch .received (.emit .received .done) .done
          (.ret (.bigint (.add .input (.big 1))))))
      (.emit (.bigint (.neg .input)) .done) .done⟩

theorem pair : Corresponds source emitted stream := ⟨by rfl', by rfl'⟩

theorem all_calls (x : Int) (h : Objects.Heap) (qs : List Request) :
    ∃ replies final, runFile (readTS source) (letters "stream") x h qs = some ⟨final, h, replies, []⟩ ∧
      runFile (readJS emitted) (letters "stream") x h qs = some ⟨final, h, replies, []⟩ ∧
      History h (stream.start x) qs replies final ∧ Idle final ∧ replies.length = qs.length :=
  pair.total x h qs

def yielded (v : Val) : Reply := .ok ⟨v, false⟩
def finished (v : Val) : Reply := .ok ⟨v, true⟩

theorem return_in_try (x : Int) (h : Objects.Heap) (first value ignored : Val) :
    runFile (readJS emitted) (letters "stream") x h [.next first, .return value, .next ignored] =
      some ⟨.completed, h, [yielded (.big x), yielded (.big (-x)), finished value], []⟩ := by
  rw [pair.2]
  rfl'

theorem throw_in_try (x : Int) (h : Objects.Heap) (reason : Val) :
    runFile (readJS emitted) (letters "stream") x h [.next .undef, .throw reason, .next .undef] =
      some ⟨.completed, h, [yielded (.big x), yielded (.big (-x)), .error (.thrown reason)], []⟩ := by
  rw [pair.2]
  rfl'

theorem override_in_finally (x : Int) (h : Objects.Heap) (first last : Val) :
    runFile (readJS emitted) (letters "stream") x h [.next .undef, .throw first, .return last] =
      some ⟨.completed, h, [yielded (.big x), yielded (.big (-x)), finished last], []⟩ := by
  rw [pair.2]
  rfl'

theorem forwarded_reference (x : Int) (h : Objects.Heap) (id : Ref) :
    runFile (readJS emitted) (letters "stream") x h
      [.next .undef, .next (.ref id), .next .undef, .next .undef] =
      some ⟨.completed, h, [yielded (.big x), yielded (.ref id),
        yielded (.big (-x)), finished (.big (x + 1))], []⟩ := by
  rw [pair.2]
  rfl'

theorem zero_reply (x : Int) (h : Objects.Heap) :
    runFile (readJS emitted) (letters "stream") x h [.next .undef, .next (.big 0), .next .undef] =
      some ⟨.completed, h, [yielded (.big x), yielded (.big (-x)), finished (.big (x + 1))], []⟩ := by
  rw [pair.2]
  rfl'

private def js (body : String) :=
  letters "export function* stream(x) {" ++ letters body ++ letters "}"

-- This is a valid generator with the cleanup yield removed. A source
-- declaration cannot supply the missing instruction on the JS side.
private def omitted := js
  "try { const sent = yield x; if (sent) { yield sent; } return x + 1n; } finally {}"

theorem mismatch : ¬ ∃ f, Corresponds source omitted f := by
  rintro ⟨other, ts, target⟩
  obtain rfl := Option.some.inj (ts.symm.trans pair.1)
  have changed : readJS omitted ≠ some stream := by decide +kernel
  exact changed target

-- Explicit throw, return yield, multiple yields, nesting and arithmetic.
theorem raised (x : Int) (h : Objects.Heap) :
    runFile (readJS (js "try { throw x; } finally { yield -x; }")) (letters "stream") x h
      [.next .undef, .next .undef] =
      some ⟨.completed, h, [yielded (.big (-x)), .error (.thrown (.big x))], []⟩ := by rfl'

theorem several (x : Int) (h : Objects.Heap) (v : Val) :
    runFile (readJS (js "yield x; yield x * 3n; return yield x - 1n;")) (letters "stream") x h
      [.next .undef, .next .undef, .next .undef, .next v] =
      some ⟨.completed, h, [yielded (.big x), yielded (.big (x * 3)),
        yielded (.big (x - 1)), finished v], []⟩ := by rfl'

theorem nested (x : Int) (h : Objects.Heap) :
    runFile (readJS (js "try { try { return x; } finally { yield 1n; } } finally { yield 2n; }"))
      (letters "stream") x h [.next .undef, .next .undef, .next .undef] =
      some ⟨.completed, h, [yielded (.big 1), yielded (.big 2), finished (.big x)], []⟩ := by rfl'

example : readJS source = none := by rfl'
example : readTS emitted = none := by rfl'
example : readJS (letters "export function* f(x: bigint) { return x; }") = none := by rfl'
example : readTS (letters "export function* f(x: bigint): Generator<bigint,bigint,number> {
  return x; }") = none := by rfl'
example : readJS (letters "export function stream(x) { return x; }") = none := by rfl'
example : readJS (emitted ++ letters "other();") = none := by rfl'
example : readJS (js "yield x;") = none := by rfl'
example : readJS (js "yield\nx; return x;") = none := by rfl'
example : readJS (js "throw\rx;") = none := by rfl'
example : readJS (js "return\nx;") = none := by rfl'
example : readJS (js "yield missing; return x;") = none := by rfl'
example : readJS (js "const x = yield x; return x;") = none := by rfl'
example : readJS (js "const v = yield x; return v + 1n;") = none := by rfl'
example : readJS (js "try { const v = yield x; } finally { return v; }") = none := by rfl'
example : readJS (js "try { yield x; } return x;") = none := by rfl'
example : readJS (js "yield* stream(x); return x;") = none := by rfl'
example : readJS (js "return 1__2n;") = none := by rfl'
example : readJS (js "return x; yield x;") = none := by rfl'


theorem certified : ProgramCorrect source emitted := pair.correct
theorem accepted : readPair source emitted = some stream := readPair_iff.mpr pair
theorem rejected : readPair source omitted = none := by
  cases found : readPair source omitted with
  | none => rfl
  | some f => exact False.elim (mismatch ⟨f, readPair_iff.mp found⟩)

-- Certifying arbitrary texts needs no generated copy of the syntax tree.
def fromText : File := (readTS source).get (by rfl')
theorem from_text : Corresponds source emitted fromText := ⟨by rfl', by rfl'⟩

private def asyncJS (body : String) :=
  letters "export async function* stream(x) {" ++ letters body ++ letters "}"

private def asyncTS (body : String) :=
  letters "export async function* stream(x: bigint): AsyncGenerator<bigint,bigint,bigint> {" ++
    letters body ++ letters "}"

private def waiting : File :=
  ⟨letters "stream", letters "x",
    .receive (letters "sent") (.awaited (.bigint (.add .input (.big 1))))
      (.ret (.awaited .received))⟩
private def waitText := "const sent = yield await (x + 1n); return await sent;"

example : Reader.readAs .async true (asyncTS waitText) = some waiting := by rfl'
example : Reader.readAs .async false (asyncJS waitText) = some waiting := by rfl'
example : (Reader.readAs .async false (asyncJS "yield await x; return x;")).isSome = true := by rfl'
example : Reader.readAs .async false (asyncJS "yield await x + 1n; return x;") = none := by rfl'
example : Reader.readAs .async false (asyncJS "yield await -x; return x;") = none := by rfl'
example : Reader.readAs .async false (asyncJS "if (await x) { yield x; } return x;") = none := by rfl'
example : Reader.readAs .async true (asyncJS waitText) = none := by rfl'
example : Reader.readAs .async false (asyncTS waitText) = none := by rfl'
example : Reader.readAs .async true source = none := by rfl'
example : Reader.readAs .async false emitted = none := by rfl'
example : Reader.readAs .async false (letters "export async\nfunction* f(x) { return x; }") = none :=
  by rfl'
example : readJS (js waitText) = none := by rfl'
example : readTS (asyncTS waitText) = none := by rfl'
example : readJS (asyncJS waitText) = none := by rfl'

end ECMA.Generators.ReadTests
