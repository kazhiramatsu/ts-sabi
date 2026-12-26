import ObjectEnumMode

namespace ECMA.Objects.EnumMode.EraseTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 6500000

private def tsConst := letters r#"const enum Flag {
    Read = 1 << 0,
    Write = 1 << 1,
    Both = Read | Write,
    Next,
    Prefix = "read",
    Label = Prefix + "y",
}

export function quote(x: bigint): bigint {
    return Flag.Label === "ready" && Flag.Both === 3
        ? x + BigInt(Flag.Next) - BigInt(Flag.Read)
        : x + BigInt(Flag.Write);
}

function quote_ensures(x: bigint, result: bigint): boolean {
    return result === x + 3n;
}
"#
private def jsConst := letters r#"export function quote(x) {
    return "ready" === "ready" && 3 === 3
        ? x + BigInt(4) - BigInt(1)
        : x + BigInt(2);
}
function quote_ensures(x, result) {
    return result === x + 3n;
}
"#

private def tsConstSigned := letters r#"const enum Offset {
    Debt = -7,
    Next,
    Double = Next * 2,
}

export function adjust(x: bigint): bigint {
    return 2n * x + BigInt(Offset.Next) + BigInt(Offset["Next"]) - BigInt(Offset.Double);
}

function adjust_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
"#
private def jsConstSigned := letters r#"export function adjust(x) {
    return 2n * x + BigInt(-6) + BigInt(-6) - BigInt(-12);
}
function adjust_ensures(x, result) {
    return result === 2n * x;
}
"#

private def tsConstFault := letters r#"const enum Price {
    Base = 5,
    Total,
}

export function fee(x: bigint): bigint {
    return x + BigInt(Price.Total);
}

function fee_ensures(x: bigint, result: bigint): boolean {
    return result === x + 5n;
}
"#
private def jsConstFault := letters r#"export function fee(x) {
    return x + BigInt(6);
}
function fee_ensures(x, result) {
    return result === x + 5n;
}
"#

private theorem accepted : (readPair tsConst jsConst).isSome = true := by rfl'
private def valid := (readPair tsConst jsConst).get accepted
private theorem matched : Corresponds tsConst jsConst valid :=
  readPair_iff.mp (Option.some_get accepted).symm
example : ProgramCorrect tsConst jsConst := matched.correct (by rfl')
example : ProgramCorrect tsConstSigned jsConstSigned := program_iff.mp (by rfl')

private theorem readBad : (readPair tsConstFault jsConstFault).isSome = true := by rfl'
private def bad := (readPair tsConstFault jsConstFault).get readBad
private theorem wrong : Corresponds tsConstFault jsConstFault bad :=
  readPair_iff.mp (Option.some_get readBad).symm
private theorem hit : bad.counterexample = some ⟨0,6⟩ := by rfl'
example : Counterexample tsConstFault jsConstFault bad ⟨0,6⟩ := wrong.exposes hit
example : ¬ProgramCorrect tsConstFault jsConstFault := wrong.refuted hit

-- Repeated references, including a literal string property access,
-- must produce two occurrences of -6 followed by one of -12.
private def signed := (Enums.Erased.readJS jsConstSigned).get (by rfl')
example : signed.program.yes.occurrences.map Enums.Integer.val = [-6,-6,-12] := by rfl'

-- A non-const typed declaration still requires the runtime object.
private def normalTS := letters "enum E{A=2}export function f(x:bigint):bigint{
  return x+BigInt(E.A);}function f_ensures(x:bigint,result:bigint):boolean{return result===x+2n;}"
private def ordinary := letters "var E;(function(E){E[E['A']=2]='A';})(E||(E={}));
  export function f(x){return x+BigInt(E.A);}function f_ensures(x,result){return result===x+2n;}"
private def erased := letters "export function f(x){return x+BigInt(2);}
  function f_ensures(x,result){return result===x+2n;}"
private def erasedTS := letters "const " ++ normalTS

example : ProgramCorrect normalTS ordinary := program_iff.mp (by rfl')
example : ProgramCorrect erasedTS erased := program_iff.mp (by rfl')
example : readPair normalTS erased = none := by decide +kernel
example : readPair erasedTS ordinary = none := by decide +kernel

-- These changes leave the selected branch and its answer unchanged,
-- but alter one or more per-occurrence replacements.
private def js (body : String) :=
  letters ("export function f(x){return " ++ body ++
    ";}function f_ensures(x,result){return result===x+2n;}")

private def ts (body : String) :=
  letters ("const enum E{A=2,B=4,S='ok'}export function f(x:bigint):bigint{return " ++ body ++
    ";}function f_ensures(x:bigint,result:bigint):boolean{return result===x+2n;}")

private def branch := ts "E.S==='ok'?x+BigInt(E.A):x+BigInt(E.B)"

example : ProgramCorrect branch (js "'ok'==='ok'?x+BigInt(2):x+BigInt(4)") :=
  program_iff.mp (by rfl')

example : [
    "'ok'==='ok'?x+BigInt(2):x+BigInt(3)",
    "'yes'==='yes'?x+BigInt(2):x+BigInt(4)",
    "1===1?x+BigInt(2):x+BigInt(4)",
    "'ok'==='ok'?x+2n:x+BigInt(4)",
    "x+BigInt(2)"
  ].all (fun src => (readPair branch (js src)).isNone) = true := by decide +kernel

private def repeated := ts "x+BigInt(E.B)-BigInt(E.A)"
private def changed := js "x+BigInt(5)-BigInt(3)"
example : (Enums.Erased.readJS changed).any Enums.Erased.File.verify = true := by rfl'
example : readPair repeated changed = none := by decide +kernel

example : [
    "x+BigInt(E[2])",
    "x+BigInt(E[E.A])",
    "x+BigInt(E[E.S])",
    "x+BigInt(E[x])",
    "x+BigInt(E['2'])",
    "x+BigInt(E['missing'])",
    "x+BigInt(E.missing)",
    "x+BigInt(E.S)",
    "x+BigInt(Other.A)",
    "x+BigInt(2)",
    "E[2]==='A'?x:0n",
    "Object.hasOwn(E,'A')?x:0n",
    "E.S==='ok'?x:BigInt(E.missing)",
    "E.S==='ok'?x:BigInt(E.S)",
    "E.S==='ok'?x:BigInt(E[0])",
    "E", "x+2n", "x+BigInt(E.A);E.A=2"
  ].all (fun body => (Enums.Erased.readTS (ts body)).isNone) = true := by decide +kernel

example : [
    "x+BigInt(E.A)",
    "x+BigInt(E['A'])",
    "E.S==='ok'?x:0n",
    "x+BigInt(1+1)",
    "x+BigInt('2')",
    "x+BigInt(-0)",
    "x+BigInt(2n)",
    "x+BigInt(02)",
    "E[2]==='A'?x:0n",
    "\nx+BigInt(2)",
    "\r\nx+BigInt(2)",
    "x+BigInt(2);throw 1"
  ].all (fun body => (Enums.Erased.readJS (js body)).isNone) = true := by decide +kernel

end ECMA.Objects.EnumMode.EraseTests
