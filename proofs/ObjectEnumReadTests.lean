import ObjectEnumRead

namespace ECMA.Objects.Enums.ReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 6500000

private def tsSpec := letters r#"enum Flags {
    None,
    Read = 1 << 0,
    Write = 1 << 1,
    Both = Read | Write,
    Same = Both,
    Extra,
    Label = "ready",
}

export function choose(x: bigint): bigint {
    return Flags[Flags.Both] === "Same" && Flags.Label === "ready" &&
        !Object.hasOwn(Flags, Flags.Label) ? x + BigInt(Flags.Extra) : 0n;
}

function choose_ensures(x: bigint, result: bigint): boolean {
    return result === x + 4n;
}
"#
private def jsSpec := letters r#"var Flags;
(function (Flags) {
    Flags[Flags["None"] = 0] = "None";
    Flags[Flags["Read"] = 1] = "Read";
    Flags[Flags["Write"] = 2] = "Write";
    Flags[Flags["Both"] = 3] = "Both";
    Flags[Flags["Same"] = 3] = "Same";
    Flags[Flags["Extra"] = 4] = "Extra";
    Flags["Label"] = "ready";
})(Flags || (Flags = {}));
export function choose(x) {
    return Flags[Flags.Both] === "Same" && Flags.Label === "ready" &&
        !Object.hasOwn(Flags, Flags.Label) ? x + BigInt(Flags.Extra) : 0n;
}
function choose_ensures(x, result) {
    return result === x + 4n;
}
"#

private def tsStrings := letters r#"enum State {
    Prefix = "state",
    Active = Prefix + "-on",
    Idle = State.Prefix + "-off",
    Alias = Active,
}

export function score(x: bigint): bigint {
    return State.Alias === "state-on" && State.Idle === "state-off" &&
        !Object.hasOwn(State, State.Active) ? 2n * x - 5n : 0n;
}

function score_ensures(x: bigint, result: bigint): boolean {
    return result === x * 2n - 5n;
}
"#
private def jsStrings := letters r#"var State;
(function (State) {
    State["Prefix"] = "state";
    State["Active"] = "state-on";
    State["Idle"] = "state-off";
    State["Alias"] = "state-on";
})(State || (State = {}));
export function score(x) {
    return State.Alias === "state-on" && State.Idle === "state-off" &&
        !Object.hasOwn(State, State.Active) ? 2n * x - 5n : 0n;
}
function score_ensures(x, result) {
    return result === x * 2n - 5n;
}
"#

private def tsSigned := letters r#"enum Offset {
    Debt = -7,
    Next,
    Mask = ~Offset.Debt,
    High = -1 >>> 0,
}

export function adjust(x: bigint): bigint {
    return Offset[-6] === "Next" && Offset[Offset.High] === "High" &&
        Offset.Mask === 6 ? x + BigInt(Offset.Next) : 0n;
}

function adjust_ensures(x: bigint, result: bigint): boolean {
    return result === x - 6n && result < x;
}
"#
private def jsSigned := letters r#"var Offset;
(function (Offset) {
    Offset[Offset["Debt"] = -7] = "Debt";
    Offset[Offset["Next"] = -6] = "Next";
    Offset[Offset["Mask"] = 6] = "Mask";
    Offset[Offset["High"] = 4294967295] = "High";
})(Offset || (Offset = {}));
export function adjust(x) {
    return Offset[-6] === "Next" && Offset[Offset.High] === "High" &&
        Offset.Mask === 6 ? x + BigInt(Offset.Next) : 0n;
}
function adjust_ensures(x, result) {
    return result === x - 6n && result < x;
}
"#

private def tsFault := letters r#"enum Mode {
    Start = 1,
    Alias = Start,
}

export function wrong(x: bigint): bigint {
    return Mode[Mode.Start] === "Start" ? x : 2n * x;
}

function wrong_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
"#
private def jsFault := letters r#"var Mode;
(function (Mode) {
    Mode[Mode["Start"] = 1] = "Start";
    Mode[Mode["Alias"] = 1] = "Alias";
})(Mode || (Mode = {}));
export function wrong(x) {
    return Mode[Mode.Start] === "Start" ? x : 2n * x;
}
function wrong_ensures(x, result) {
    return result === x;
}
"#

example : ProgramCorrect tsSpec jsSpec := program_iff.mp (by rfl')
example : ProgramCorrect tsSigned jsSigned := program_iff.mp (by rfl')
example : ProgramCorrect tsStrings jsStrings := program_iff.mp (by rfl')

private def bad := (readTS tsFault).get (by rfl')
private theorem wrong : Corresponds tsFault jsFault bad := readPair_iff.mp (by rfl')
example : Counterexample tsFault jsFault bad ⟨1,2⟩ := wrong.exposes (by rfl')
example : ¬ProgramCorrect tsFault jsFault := wrong.refuted (o := ⟨1,2⟩) (by rfl')

-- The later alias overwrote only the reverse property. Its insertion
-- position is still the original one. Each write remains in the log.
private def key (name : String) := Key.str (Reader.units (letters name))

example : (record bad.program.table).ownKeys = [key "1", key "Start", key "Alias"] := by rfl'
example : bad.program.events = [
    .define holder (key "Start") (.prim (.num (.fromBig 1))),
    .define holder (key "1") (.prim (.str (Reader.units (letters "Start")))),
    .define holder (key "Alias") (.prim (.num (.fromBig 1))),
    .define holder (key "1") (.prim (.str (Reader.units (letters "Alias"))))
  ] := by rfl'

private def typed (decl : String) :=
  letters (decl ++ " export function f(x:bigint):bigint{return x;}" ++
    "function f_ensures(x:bigint,result:bigint):boolean{return result===x;}")

private def js (body : String) (arg := "E||(E={})") (code := "return x;") (param := "x") :=
  letters ("var E;(function(E){" ++ body ++ "})(" ++ arg ++ ");" ++
    "export function f(" ++ param ++ "){" ++ code ++
    "}function f_ensures(" ++ param ++ ",result){return result===" ++ param ++ ";}")

private def emitA := "E[E['A']=1]='A';"
private def emitB := "E[E['B']=1]='B';"
private def original := typed "enum E{A=1,B=A}"
private def altered := js (emitB ++ emitA)

example : ProgramCorrect original (js (emitA ++ emitB)) := program_iff.mp (by rfl')

-- Reordering the two assignments changes the last reverse name. The
-- result alone would not distinguish the two programs in this example.
example : (readJS altered).any File.verify = true := by rfl'
example : readPair original altered = none := by decide +kernel
example : readPair original (js (emitA ++ "E[E['B']=2]='B';")) = none := by decide +kernel
example : readPair original (js (emitA ++ "E['B']='1';")) = none := by decide +kernel

example : (["const enum E{A}", "export enum E{A}", "declare enum E{A}",
    "enum E{A}enum E{B=2}", "enum E{A,A}", "enum E{__proto__}",
    "enum E{A='s',B}", "enum E{A=B,B=1}", "enum E{A=call()}",
    "enum E{A=1.5}", "enum E{A=-0}", "enum E{A=4294967295,B}",
    "enum E{A=1.0}", "enum E{A=0xFF}", "enum E{A=00}",
    "enum E{A=1/0}", "enum E{A=1%0}", "enum E{A=1 < < 2}",
    "enum x{A}", "enum f{A}", "enum f_ensures{A}", "enum BigInt{A}"]
  |>.all (fun source => (readTS (typed source)).isNone)) = true := by decide +kernel

example : [
    js "E['A']=1;",
    js "E[E['A']='private']='A';",
    js "E[E['A']=1]='B';",
    js "E[X['A']=1]='A';",
    js "X[E['A']=1]='A';",
    js "E[E['A']=1+0]='A';",
    js (emitA ++ emitA),
    js "E['__proto__']='A';",
    js "E[E['A']=1]='A'",
    js emitA "E && (E = {})",
    js emitA "X || (E = {})",
    js emitA "E || (X = {})",
    js emitA "E || (E = {B: 1})",
    js emitA (param := "E"),
    js emitA (param := "BigInt"),
    js emitA (param := "x:bigint"),
    js emitA (code := "return\nx;"),
    js emitA (code := "return\rx;"),
    js emitA (code := "return\r\nx;"),
    js emitA (code := "E.A=2;return x;"),
    js emitA (code := "return E.A;"),
    js emitA (code := "return BigInt(E.B);"),
    js emitA (code := "return E.A==1?x:0n;"),
    js emitA (code := "return E[x]==='A'?x:0n;"),
    js emitA (code := "return X[X.A]==='A'?x:0n;"),
    js "E['A']='text';" (code := "return BigInt(E.A);")
  ].all (fun source => (readJS source).isNone) = true := by decide +kernel

end ECMA.Objects.Enums.ReadTests
