import EcmaExpressionLaws
import EcmaScope
import EcmaValidity

namespace ECMA.ExpressionTests
open Source Primitive

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096

private def program (body : String) : Program :=
  (read (letters ("export function f(x) { " ++ body ++ " }"))).getD []

private def check (src : String) (c : Completion) (vs : List Value := []) : Prop :=
  let p := program src
  invoke p 192 [] (letters "f") vs = .done c ∧
    ((findProc p [] (letters "f")).bind fun f => Eval.eval p 2 f vs) = some c

-- The parser preserves both the comma's low precedence and the
-- distinction between a sequence and positional arguments.
example : check "return 1n, false ? 2n : 3n, 4n;" (.ok (.big 4)) := by constructor <;> rfl'
example : check "return (1n, 2n) + 3n;" (.ok (.big 5)) := by constructor <;> rfl'
example : check "return 1n / 0n, 1n + 1;" (.error .rangeError) := by constructor <;> rfl'
example : check "return false ? 1n / 0n : 1n, 0n;" (.ok (.big 0)) := by constructor <;> rfl'
example : check "const y = (1n, 2n); return y;" (.ok (.big 2)) := by constructor <;> rfl'
example : check "if (0, 1) return 1n, 2n; else return 3n;" (.ok (.big 2)) := by constructor <;> rfl'
example : check "return Boolean(0, 1);" (.ok (.bool false)) := by constructor <;> rfl'
example : check "return Boolean((0, 1));" (.ok (.bool true)) := by constructor <;> rfl'
example : check "return 'ab'[0, 1];" (.ok (.str [98])) := by constructor <;> rfl'
example : check "return (null, 'a').charAt();" (.ok (.str [97])) := by constructor <;> rfl'

example : check "return void (1n, 2n);" (.ok .undef) := by constructor <;> rfl'
example : check "return void (1n / 0n), 1n;" (.error .rangeError) := by constructor <;> rfl'
example : check "return void x === undefined;" (.ok (.bool true)) [.big 1] := by constructor <;> rfl'
example : check "; debugger; void 0; return 2n;" (.ok (.big 2)) := by constructor <;> rfl'
example : check "1n / 0n; return 2n;" (.error .rangeError) := by constructor <;> rfl'
example : check "return +x;" (.ok (.num .negZero)) [.num .negZero] := by constructor <;> rfl'
example : check "return +x;" (.error .typeError) [.big 1] := by constructor <;> rfl'
example : check "return +x;" (.error .typeError) [.sym 1] := by constructor <;> rfl'
example : check "return +x;" (.ok (.num .nan)) [.undef] := by constructor <;> rfl'

-- Raw line endings become LF, escaped line endings disappear. Ordinary
-- quotes and comments cannot create tags or interpolations.
example : check "return `A\r\nB\rC\nD`;" (.ok (.str [65,10,66,10,67,10,68])) := by
  constructor <;> rfl'
example : check "return `A\\\r\nB\\\nC`;" (.ok (.str [65,66,67])) := by constructor <;> rfl'
example : check "return `\\`\\${x}\\uD800`;" (.ok (.str [96,36,123,120,125,0xd800])) := by
  constructor <;> rfl'
example : check "return `'\"`;" (.ok (.str [39,34])) := by constructor <;> rfl'
example : check "return `${'`'}${'}'}`;" (.ok (.str [96,125])) := by constructor <;> rfl'
example : check "/* ` */ return `${1n /* } */}`;" (.ok (.str [49])) := by constructor <;> rfl'
example : check "return `${1n // }\n}`;" (.ok (.str [49])) := by constructor <;> rfl'
example : check "return `${'\\uD83D'}\\uDE00`.codePointAt(0);" (.ok (.num (.fromBig 0x1f600))) := by
  constructor <;> rfl'
example : check "return `${1n, -0}${false}` === '0false';" (.ok (.bool true)) := by
  constructor <;> rfl'
example : check "return `${x}${1n / 0n}`;" (.error .typeError) [.sym 0] := by
  constructor <;> rfl'
example : check "return `${1n / 0n}${x}`;" (.error .rangeError) [.sym 0] := by
  constructor <;> rfl'
example : check "return `a${undefined}b` === 'aundefinedb';" (.ok (.bool true)) := by
  constructor <;> rfl'
example : invoke (program "return `${0.1}`;") 192 [] (letters "f") [] = .unsupported := by rfl'

-- The primitive lowering requires immediate ToString before another
-- substitution is evaluated. The shape also witnesses a single read
-- of each operand, with no call to a user-visible helper.
example : (program "return `a${x}b${0n}c`;").map Proc.body =
    [Templates.expression (.lit (.str [97]))
      [⟨.var (letters "x"), [98]⟩, ⟨.lit (.big 0), [99]⟩]] := by rfl'

-- Reject tags, detached calls, unmatched delimiters, empty operands and
-- nested template syntax. An input spelling cannot forge a sequence.
example : [
    "return x`a`;", "return (x)`a`;", "return x /* tag */ `${x}`;", "return x\n`a`;",
    "return `a``b`;", "return x.charAt`0`;", "return `${`nested`}`;",
    "return `${}`;", "return `${(1}`;", "return `${1)}`;", "return `\\8`;",
    "return `${x`;", "return\n`a`;", "return (1,);", "return (,1);",
    "return (1,,2);", "return (0,x.charAt)(0);", "return (0,Math.max)(0);"
  ].all (fun src => (program src).isEmpty) := by decide +kernel
example : (Sequences.body 10 [.word [], .group 40 [.word [49], .punct 44, .word [50]]]).isNone :=
  by decide +kernel
example : ¬ Bounded (program "return (f(x), 0n);") := by decide +kernel
example : ¬ Bounded (program "return `${f(x)}`;") := by decide +kernel
example : Scoped (program "return `${x}`;") := by decide +kernel
example : LiteralsValid (program "return `${x}`;") := by decide +kernel

-- Escapes stop at their own digit boundary. A line continuation after
-- a complete NUL escape does not make a following digit part of it.
example : check "return `\\0\\\r\n1`;" (.ok (.str [0,49])) := by constructor <;> rfl'
example : check "return `\\0\\\u20281`;" (.ok (.str [0,49])) := by constructor <;> rfl'
example : check "return `\\u0024{x}\\${x}`;" (.ok (.str [36,123,120,125,36,123,120,125])) := by
  constructor <;> rfl'
example : [
    "return `\\x\\\n41`;", "return `\\u00\\\r\n41`;", "return `\\u{A\\\rF}`;",
    "return `\\x0\\\u20281`;", "return `\\u{\\\u2029F}`;"
  ].all (fun src => (program src).isEmpty) := by decide +kernel

-- Neither whitespace nor comments may assemble a different token.
example : [
    "return 1 < = 2;", "return 1 >/* comment */= 2;", "return x ?\n? 2;",
    "return `${x ?/**/? 1}`;", "return 1\u200b+2;", "return 1\u0085+2;",
    "return x ?? false && true;", "return x || false ?? true;"
  ].all (fun src => (program src).isEmpty) := by decide +kernel
example : check "return true ? .5 : 0;" (.ok (.num (.ord 0x3fe0000000000000))) := by
  constructor <;> rfl'
example : check "return (x ?? false) || true;" (.ok (.bool true)) := by constructor <;> rfl'
example : check "return (x || false) ?? true;" (.ok (.bool false)) := by constructor <;> rfl'
example : check "return `\u0085\u200b`;" (.ok (.str [0x85,0x200b])) := by constructor <;> rfl'

-- Escapes are allowed in identifiers, including substitution expressions,
-- but cannot spell keywords, strict-mode numeric tokens or separators.
example : check "const \\u0061 = 1n; return `${\\u{61}}`;" (.ok (.str [49])) := by
  constructor <;> rfl'
example : check "return 'ab'.\\u0063harAt(0);" (.ok (.str [97])) := by constructor <;> rfl'
example : check "return 0x1_f + 0b1_0 + 1_2;" (.ok (.num (.fromBig 45))) := by
  constructor <;> rfl'
example : [
    "ret\\u0075rn 1;", "return \\u{6e}ull;", "return tr\\u0075e;", "return 1\\u0030;",
    "return \\u0031;", "return `${\\u0074rue}`;", "return \\u0074ypeof 1;",
    "const static = 1; return static;", "const \\u{110000} = 1; return \\u{110000};",
    "return 00;", "return 01n;", "return 1__2;", "return 0_1;", "return 0x_a;",
    "return 1_e2;", "return 1e_2;", "return 1_.2;", "return 1._2;", "return 1_n;"
  ].all (fun src => (program src).isEmpty) := by decide +kernel

end ECMA.ExpressionTests
