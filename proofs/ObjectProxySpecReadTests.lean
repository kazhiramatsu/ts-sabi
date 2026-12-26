import ObjectProxySpecRead

namespace ECMA.Objects.Proxy.SourceProgram.Spec.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

-- The two strict TypeScript fixtures share the same exported function.
private def ts := letters "interface Cell {
    x: bigint;
    y: bigint;
}

export function adjust(target: Cell, delta: bigint): bigint {
    const view = new Proxy(target, {
        get(t) {
            return t.y;
        },
        set(t, key, value: bigint) {
            t.y = t.y + value;
            return value !== 0n;
        }
    });
    view.x = delta;
    return view.x;
}
"
private def js := letters "export function adjust(target, delta) {
    const view = new Proxy(target, {
        get(t) {
            return t.y;
        },
        set(t, key, value) {
            t.y = t.y + value;
            return value !== 0n;
        }
    });
    view.x = delta;
    return view.x;
}
"
private def source := ts ++ letters "
function adjust_ensures(
    before: Cell,
    delta: bigint,
    after: Cell,
    result: bigint | undefined,
    frozenX: boolean,
    writableY: boolean,
    calls: string
): boolean {
    return after.x === before.x &&
        (writableY ? after.y === before.y + delta : after.y === before.y) &&
        (writableY && delta !== 0n && (!frozenX || delta === before.x)
            ? calls === \"set,get\"
            : calls === \"set\") &&
        (writableY && delta !== 0n &&
            (!frozenX || (delta === before.x && before.y + delta === before.x))
            ? result === after.y
            : result === undefined);
}
"
private def emitted := js ++ letters "function adjust_ensures(before, delta, after, result, frozenX, writableY, calls) {
    return after.x === before.x &&
        (writableY ? after.y === before.y + delta : after.y === before.y) &&
        (writableY && delta !== 0n && (!frozenX || delta === before.x)
            ? calls === \"set,get\"
            : calls === \"set\") &&
        (writableY && delta !== 0n &&
            (!frozenX || (delta === before.x && before.y + delta === before.x))
            ? result === after.y
            : result === undefined);
}
"
private def badSource := ts ++ letters "
function adjust_ensures(
    before: Cell,
    delta: bigint,
    after: Cell,
    result: bigint | undefined,
    frozenX: boolean,
    writableY: boolean,
    calls: string
): boolean {
    return result === undefined ? after.y === before.y : true;
}
"
private def badEmitted := js ++ letters "function adjust_ensures(before, delta, after, result, frozenX, writableY, calls) {
    return result === undefined ? after.y === before.y : true;
}
"

private theorem accepted : (readPair source emitted).isSome = true := by rfl'
private def adjust := (readPair source emitted).get accepted
private theorem pair : Corresponds source emitted adjust :=
  readPair_iff.mp (Option.some_get accepted).symm
private theorem checked : adjust.verify = true := by rfl'

example : ProgramCorrect source emitted := pair.correct checked
example : check source emitted = true := program_iff.mpr (pair.correct checked)

private theorem supported : (readPair badSource badEmitted).isSome = true := by rfl'
private def fault := (readPair badSource badEmitted).get supported
private theorem matched : Corresponds badSource badEmitted fault :=
  readPair_iff.mp (Option.some_get supported).symm

-- x is non-configurable and non-writable. The setter first changes y.
-- The invariant fails because 1 is not SameValue to x=2. The attempted
-- assignment throws but the write y=3 remains committed.
private def witness : Observation := ⟨2, 2, 1, true, true, 2, 3, none, "set"⟩
private theorem failed : fault.counterexample = some witness := by rfl'
example : ¬ProgramCorrect badSource badEmitted := matched.refuted failed
example : Counterexample badSource badEmitted fault witness := matched.exposes failed

private def program : SourceProgram.File :=
  ⟨letters "adjust", letters "target", letters "delta", letters "view",
    ⟨[letters "t"], .y⟩,
    ⟨[letters "t", letters "key", letters "value"],
      .binary .add .y .input, .compare false .input (.literal 0)⟩, true⟩

example : adjust.program = program := by rfl'

private def observeCall (c : Cell) (v : Int) := do
  let out ← program.invoke places v (heap c)
  extract places c v out

private def fixed (y : Int) (w : Bool) : Cell :=
  ⟨⟨2, false, false, false⟩, ⟨y, w, true, false⟩⟩
private def free (y : Int) : Cell := ⟨⟨2, false, true, true⟩, ⟨y, true, true, true⟩⟩

example : observeCall (fixed 2 true) 1 = some witness := by rfl'
example : observeCall (fixed 2 false) 2 =
    some ⟨2, 2, 2, true, false, 2, 2, none, "set"⟩ := by rfl'
example : observeCall (fixed 3 true) 2 =
    some ⟨2, 3, 2, true, true, 2, 5, none, "set,get"⟩ := by rfl'
example : observeCall (fixed 0 true) 2 =
    some ⟨2, 0, 2, true, true, 2, 2, some 2, "set,get"⟩ := by rfl'
example : observeCall (free 9) (-3) =
    some ⟨2, 9, -3, false, true, 2, 6, some 6, "set,get"⟩ := by rfl'
example : observeCall (free 9) 0 =
    some ⟨2, 9, 0, false, true, 2, 9, none, "set"⟩ := by rfl'

private def predicate (expr : String) := readJS (js ++ letters
  ("function adjust_ensures(before,delta,after,result,frozenX,writableY,calls){return " ++
    expr ++ ";}"))

example : (predicate "result === undefined || result === after.y").any File.verify = true := by rfl'
example : (predicate "after.x === before.x && (calls === 'set' || calls === 'set,get')").any
    File.verify = true := by rfl'
example : predicate "after.x == before.x" = none := by rfl'
example : predicate "result === before.y" = none := by rfl'
example : predicate "calls === 'get,set'" = none := by rfl'
example : predicate "before.x === before.y - delta" = none := by rfl'
example : predicate "result !== unknown" = none := by rfl'
example : predicate "after.y === before.y;return true" = none := by rfl'
example : predicate "\nresult === after.y" = none := by rfl'
example : predicate "\rresult === after.y" = none := by rfl'
example : predicate "\r\nresult === after.y" = none := by rfl'
example : readJS (js ++ letters
    "function adjust_ensures(before,delta,after,result,writableY,frozenX,calls){return true;}") =
    none := by rfl'
example : readTS (ts ++ letters "function adjust_ensures(before:Cell,delta:bigint,after:Cell,
    result:bigint,frozenX:boolean,writableY:boolean,calls:string):boolean{return true;}") =
    none := by rfl'
example : readPair source badEmitted = none := by rfl'
example : readJS source = none := by rfl'
example : readTS emitted = none := by rfl'
example : readJS js = none := by rfl'

end ECMA.Objects.Proxy.SourceProgram.Spec.ReadTests
