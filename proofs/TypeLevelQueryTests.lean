import TypeLevel

namespace Source.TypeLevel.QueryTests

set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

def valid := letters r#"export const mode = "safe" as const;
type mode = "type";
export type check_value = [typeof mode, "safe"];
export type check_alias = [mode, "type"];

const row = ["x", -3, true, 9n, null,] as const;
type Row = typeof row;
export type check_readonly = [Row, readonly ["x", -3, true, 9n, null]];
export type check_length = [Row["length"], 5];
export type check_element = [typeof row[number], "x" | -3 | true | 9n | null];
export type check_slot = [typeof row[1], -3];
const empty = [] as const;
export type check_empty = [typeof empty, readonly []];

type Echo<mode> = typeof mode;
export type check_local = [Echo<123>, "safe"];
const Uppercase = "ok" as const;
export type check_utility = [Uppercase<typeof Uppercase>, "OK"];
type Handler = (key: typeof mode) => typeof Uppercase;
export type check_parameter = [Parameters<Handler>[0], "safe"];
export type check_result = [ReturnType<Handler>, "ok"];

const colors = ["red", "blue"] as const;
type Tag<K extends typeof colors[number]> = K extends "red" ? typeof mode : 0;
export type Tag_ensures<K extends "red" | "blue"> = K extends "red" ? "safe" : 0;
"#
def invalid := letters r#"const mode = "safe" as const;
const row = ["left", "right"] as const;
export type check_widening = [typeof mode, string];
export type check_mutable = [typeof row, ["left", "right"]];
export type check_slot = [typeof row[0], "right"];
export type check_length = [typeof row["length"], 1];
export type check_last = [typeof row[1], "right"];
export type check_element = [typeof row[number], "left"];
"#

theorem certified : ProgramCorrect valid ∧
    (read valid).map File.counts = some [1,1,1,1,1,1,1,1,1,1,1,4] := by
  have computed : (read valid).map (fun f => (f.decideAll, f.counts)) =
      some (true,[1,1,1,1,1,1,1,1,1,1,1,4]) := by decide +kernel
  obtain ⟨f,parsed,eq⟩ := Option.map_eq_some_iff.mp computed
  obtain ⟨yes,counts⟩ := Prod.mk.inj eq
  exact ⟨(program_iff parsed).mp yes,by rw [parsed,Option.map_some,counts]⟩

def widened : Witness :=
  ⟨letters "check_widening",[],letters "\"safe\"",letters "string",true,letters "string"⟩

def mutable : Witness :=
  ⟨letters "check_mutable",[],letters "readonly [\"left\", \"right\"]",letters "[\"left\", \"right\"]",
    false,letters "readonly [\"left\", \"right\"]"⟩

def slot : Witness :=
  ⟨letters "check_slot",[],letters "\"left\"",letters "\"right\"",false,letters "\"left\""⟩

def length : Witness :=
  ⟨letters "check_length",[],letters "2",letters "1",false,letters "2"⟩

def element : Witness :=
  ⟨letters "check_element",[],letters "\"left\" | \"right\"",letters "\"left\"",false,letters "\"right\""⟩

theorem counterexamples : ∃ f, Corresponds invalid f ∧
    CounterexampleAt invalid f 0 widened ∧
    CounterexampleAt invalid f 1 mutable ∧
    CounterexampleAt invalid f 2 slot ∧
    CounterexampleAt invalid f 3 length ∧
    CorrectAt invalid f 4 ∧
    CounterexampleAt invalid f 5 element ∧
    ¬ ProgramCorrect invalid := by
  have computed : (read invalid).map File.verdicts =
      some [some widened,some mutable,some slot,some length,none,some element] := by decide +kernel
  obtain ⟨f,parsed,observed⟩ := Option.map_eq_some_iff.mp computed
  have h := read_iff.mp parsed
  refine ⟨f,h,h.exposesAt ?_,h.exposesAt ?_,h.exposesAt ?_,h.exposesAt ?_,h.correctAt ?_,
    h.exposesAt ?_,h.refutedProgram (w := widened) (i := 0) ?_⟩ <;> rw [observed] <;> rfl

-- No TDZ reads, accessors, executable initializers, scope capture or widening.
theorem rejects : [
    "type check_x = [typeof x, 1]; const x = 1 as const;",
    "type x = 1; type check_x = [typeof x, 1];",
    "const x = 1 as const; type check_x = [x, 1];",
    "const x = 1 as const; type F = (x: 2) => typeof x; type check_x = [ReturnType<F>, 1];",
    "const x = 1 as const; type F = (a: typeof x, x: 2) => 0; type check_x = [Parameters<F>[0], 1];",
    "const x = 1 as const; const x = 2 as const; type check_x = [typeof x, 2];",
    "let x = 1 as const; type check_x = [typeof x, 1];",
    "const x: number = 1 as const; type check_x = [typeof x, 1];",
    "const x = [1]; type check_x = [typeof x, readonly [1]];",
    "const x = 1 as number; type check_x = [typeof x, 1];",
    "const x = 1\nas const; type check_x = [typeof x, 1];",
    "export const x = 1\ras const; type check_x = [typeof x, 1];",
    "const x = 1/*\r\n*/as const; type check_x = [typeof x, 1];",
    "const x = 1\u2028as const; type check_x = [typeof x, 1];",
    "const x = `key`\nas const; type check_x = [typeof x, 'key'];",
    "const x = [`key`, 1]/*\n*/as const; type check_x = [0, 0];",
    "const x = 9007199254740992 as const; type check_x = [0, 0];",
    "const x = null as const; type check_x = [0, 0];",
    "const x = [undefined] as const; type check_x = [0, 0];",
    "const x = [x] as const; type check_x = [0, 0];",
    "const x = [a] as const; const a = 1 as const; type check_x = [0, 0];",
    "const x = [obj.field] as const; type check_x = [0, 0];",
    "const x = [call()] as const; type check_x = [0, 0];",
    "const x = [1,,3] as const; type check_x = [0, 0];",
    "const x = [[1]] as const; type check_x = [0, 0];",
    "const x = [1,...arr] as const; type check_x = [0, 0];",
    "const x = [1] as const; type check_x = [typeof x.length, 1];",
    "const x = [1] as const; x[0] = 2; type check_x = [0, 0];",
    "type check_x = [1, 1]; const x = get() as const;"
  ].all (fun text => (read (letters text)).isNone) = true := by decide +kernel

theorem precision : ProgramCorrect (letters r#"const x = [-0, -123456789012345678901234567890n,
    false, "📦", `key`,] /*closed*/ as const;
type check_x = [typeof x, readonly [0, -123456789012345678901234567890n, false, "\uD83D\uDCE6", "key"]];
"#) := decide_iff.mp (by decide +kernel)

end Source.TypeLevel.QueryTests
