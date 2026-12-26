import GenericPairRead

namespace ECMA.GenericPairs.Tests
open Source (letters)
open ECMA.Assertions (Input)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def ts := letters r#"export function coalesce<T, U>(x: T | undefined, y: U): T | U {
    return x ?? y;
}

export function takeBig<T extends bigint | string, U>(x: T, y: U): (T & bigint) | U {
    if (typeof x === "bigint") {
        return x;
    }
    return y;
}

export function firstTruthy<T, U>(x: T, y: U): T | U {
    return x || y;
}

export function both<T extends object, U extends object>(x: T, y: U): U {
    return x && y;
}

export function choose<T, U>(x: T, y: U): T | U {
    return x && typeof y !== "undefined" ? y : x;
}
"#
private def js := letters r#"export function coalesce(x, y) {
    return x ?? y;
}
export function takeBig(x, y) {
    if (typeof x === "bigint") {
        return x;
    }
    return y;
}
export function firstTruthy(x, y) {
    return x || y;
}
export function both(x, y) {
    return x && y;
}
export function choose(x, y) {
    return x && typeof y !== "undefined" ? y : x;
}
"#

private theorem seen : (readPair ts js).isSome = true := by rfl'
private def good := (readPair ts js).get seen
private theorem pair : Corresponds ts js good := readPair_iff.mp (Option.some_get seen).symm
private theorem positives : good.verdicts.all Option.isNone = true := by rfl'
private theorem certified : ProgramCorrect ts js := pair.allProved positives

example : TypeCorrect ts := certified.typed
example : TypeCorrect ts := pair.parsed.allProved positives
example : good.count = 5 := by rfl'
example : good.names = ["coalesce", "takeBig", "firstTruthy", "both", "choose"].map letters := by rfl'
example : CorrectAt ts js good 1 := pair.correctAt (by rfl')

private def faultTS := letters r#"export function swapped<T extends string, U extends string>(x: T, y: U): T {
    if (x && y) {
        return y as unknown as T;
    }
    return x;
}

export function lost<T extends bigint, U>(x: T | undefined, y: U): T {
    return (x ?? y) as T;
}

export function overlap<T extends bigint, U extends bigint>(x: T, y: U): T & U {
    return x as unknown as T & U;
}

export function keep<T, U>(x: T, y: U): T {
    return x;
}
"#
private def faultJS := letters r#"export function swapped(x, y) {
    if (x && y) {
        return y;
    }
    return x;
}
export function lost(x, y) {
    return (x ?? y);
}
export function overlap(x, y) {
    return x;
}
export function keep(x, y) {
    return x;
}
"#

private theorem matched : (readPair faultTS faultJS).isSome = true := by rfl'
private def bad := (readPair faultTS faultJS).get matched
private theorem fault : Corresponds faultTS faultJS bad :=
  readPair_iff.mp (Option.some_get matched).symm

private def swap : Witness := ⟨.text, .text, true, true, .right⟩
private def lost : Witness := ⟨.undef, .emptyText, false, true, .right⟩
private def meet : Witness := ⟨.zeroBig, .big, true, true, .left⟩
private theorem first : bad.verdicts[0]? = some (some swap) := by rfl'
private theorem second : bad.verdicts[1]? = some (some lost) := by rfl'
private theorem third : bad.verdicts[2]? = some (some meet) := by rfl'
private theorem fourth : bad.verdicts[3]? = some none := by rfl'

example : CounterexampleAt faultTS faultJS bad 0 swap := fault.exposesAt first
example : CounterexampleAt faultTS faultJS bad 1 lost := fault.exposesAt second
example : CounterexampleAt faultTS faultJS bad 2 meet := fault.exposesAt third
example : CorrectAt faultTS faultJS bad 3 := fault.correctAt fourth
example : TypeCounterexampleAt faultTS bad 1 lost := fault.parsed.exposesAt second
example : ¬TypeCorrectAt faultTS bad 2 := fault.parsed.refutedAt third
example : ¬TypeCorrect faultTS := fault.parsed.refutedProgram first
example : ¬ProgramCorrect faultTS faultJS := fault.refutedProgram second
example : ¬CorrectAt faultTS faultJS bad 0 := fault.refutedAt first

example : swap.first.value = .prim (.str [97]) := rfl
example : swap.second.value = .prim (.str [98]) := rfl
example : swap.output = .prim (.str [98]) := rfl
example (v : Input) : ¬lost.first.inst v := fun h => Bool.noConfusion h.1
example : lost.output = .prim (.str []) := rfl
example : meet.first.value = .prim (.big 0) := rfl
example : meet.second.value = .prim (.big (-1)) := rfl
example : meet.output = .prim (.big 0) := rfl

-- Equal runtime tags alone cannot justify exchanging the inputs.
example : ¬swap.first.inst swap.output := by
  rintro ⟨_, same⟩
  change Input.prim (.str [98]) = .prim (.str [97]) at same
  simp at same

example (x y : Input) : (readJS js).bind (fun code =>
    invoke code (letters "coalesce") (.prim .null) y) = some y ∧
    (readJS js).bind (fun code => invoke code (letters "coalesce") x x) = some x := by
  constructor
  · rfl'
  · have run : (readJS js).bind (fun code => invoke code (letters "coalesce") x x) =
        some ((if x.missing .either then Side.right else Side.left).pick x x) := by rfl'
    rw [run]
    split <;> rfl

example (a b : Nat) : (readJS js).bind (fun code =>
    invoke code (letters "both") (.obj a) (.fn b)) = some (.fn b) := by rfl'
example (a b : Nat) : (readJS js).bind (fun code =>
    invoke code (letters "firstTruthy") (.fn a) (.obj b)) = some (.fn a) := by rfl'
example (a b : Nat) : (readJS js).bind (fun code =>
    invoke code (letters "choose") (.prim (.sym a)) (.prim (.sym b))) =
      some (.prim (.sym b)) := by rfl'
example (z : Input) : (readJS js).bind (fun code =>
    invoke code (letters "firstTruthy") (.prim (.num .negZero)) z) = some z := by rfl'

private def tsOK (s : String) := (readTS (letters s)).isSome
private def jsOK (s : String) := (readJS (letters s)).isSome
private def typed := letters "export function fst<A, B>(a: A, b: B): A { return a; }"
example : (readPair typed (letters "export function fst(a, b) { return b; }")).isSome =
    false := by rfl'
example : (readPair typed (letters "export function fst(a, b) { return a; }")).isSome =
    true := by rfl'
example : tsOK "export function f<A, A>(a: A, b: A): A { return a; }" = false := by rfl'
example : tsOK "export function f<A, B>(a: B, b: A): B { return a; }" = false := by rfl'
example : tsOK "export function f<A, B extends A>(a: A, b: B): A { return b; }" =
    false := by rfl'
example : tsOK "export function f<A, B>(a: A, b: B): B { return a\nas unknown as B; }" =
    false := by rfl'
example : jsOK "export function f(a, a) { return a; }" = false := by rfl'
example : jsOK "export function f(a, b) { return a as unknown as B; }" = false := by rfl'
example : jsOK "export function f(a, b) { return a ? ? b; }" = false := by rfl'
example : jsOK "export function f(a, b) { return\r\na ?? b; }" = false := by rfl'
example : jsOK "export function f(a, b) { return a() || b; }" = false := by rfl'
example : jsOK "export function f(a, b) { return a.z ?? b; }" = false := by rfl'
example : jsOK "export function f(a, b) { if (external) { return a; } return b; }" =
    false := by rfl'
example : jsOK "export function f(a, b) { return a ?? b || a; }" = false := by rfl'
example : jsOK "export function f(a, b) { return a; } export function f(x, y) { return x; }" =
    false := by rfl'
example : jsOK "export function f(a, b) { if (!a || b == null) return b; else return a; }" =
    true := by rfl'
example : jsOK "export function f(a, b) { return a !== null && b ? b : a; }" = true := by rfl'

end ECMA.GenericPairs.Tests
