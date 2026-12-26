import EcmaPureTextContract
import EcmaPureTextIndexBox
import EcmaTextFacts

namespace ECMA.Purity.TextIndexTests
open Primitive Eval.Symbolic
set_option maxRecDepth 8000
set_option exponentiation.threshold 4096

-- The actual string argument and index are sufficient. No assumption
-- about the current prototype or the host is required.
private def atKey : Proc :=
  ⟨[],[],true,[102],[[120],[105]],.prim .textIndex [.var [120],.var [105]]⟩
private def zero : Value := .num (.ord 0)
private def half : Value := .num (.ord 0x3fe0000000000000)
private def first : Proc := {atKey with
  params := [[120]]
  body := .cond (.bin .gt (.prim .length [.var [120]]) (.lit zero))
    (.prim .textIndex [.var [120],.lit zero]) (.lit (.str []))}

example : ECMA.read (Source.letters "export function f(x,i){return x[i];}") =
    some [atKey] := by rfl'
example : ECMA.read (Source.letters "export function f(x){return x.length>0?x[0]:'';}") =
    some [first] := by rfl'
example : Text.Approved [first] := by decide +kernel
example : ¬Isolated [first] := by decide +kernel

private theorem checked (units : JSText.Units) (key : Value) (i : Nat)
    (atIndex : Text.Index key i) (lt : i < units.length) :
    Text.eval [atKey] 1 atKey [.str units,key] = some (.ok (.str [units[i]])) := by
  have ok := (Text.index_iff [atKey] (atKey.enter [.str units,key]) [key,.str units] []).mpr
    ⟨key,units,i,rfl,atIndex,lt⟩
  have allowed : Text.dispatch (.prim .textIndex) [key,.str units] [] = true := by
    simpa only [Text.external,Bool.not_eq_false'] using ok
  change (if Text.dispatch (.prim .textIndex) [key,.str units] [] then
    native .textIndex [.str units,key] else none) = _
  rw [ite_eq_left allowed]
  exact Text.index_native atIndex lt

example (units : JSText.Units) (key : Value) (i : Nat)
    (atIndex : Text.Index key i) (lt : i < units.length) :
    Text.Always [atKey] 0 [.str units,key] (.ok (.str [units[i]])) := by
  have cert : Text.Certified [atKey] :=
    ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact cert.always.mpr ⟨atKey,rfl,rfl,Text.red (checked units key i atIndex lt)⟩

private theorem above_zero (n : JSNumber) :
    binary .gt (.num n) zero = some (.ok (.bool ((JSNum.ord 0).lt n.raw))) := rfl

-- All valid inputs, including empty and ill-formed UTF-16 strings.
example (s : JSText.Units) (valid : JSText.Valid s) :
    Text.eval [first] 1 first [.str s] = some (.ok (.str (s.take 1))) := by
  have positive := length_gt_ord s valid 0
  rw [zero_before] at positive
  change Eval.seq (binary .gt (.num (.fromBig s.length)) zero) (fun x =>
    if truthy x then Text.eval [atKey] 1 atKey [.str s,zero] else some (.ok (.str []))) = _
  rw [above_zero,positive]
  cases s with
  | nil => rfl'
  | cons u us =>
    have pos : Text.Index zero 0 := (JSNumber.position_iff (.ord 0) 0).mp (by decide +kernel)
    exact checked (u :: us) zero 0 pos (by simp)

-- Type guard and two short circuits, over every admitted primitive tag.
private def startsA : Proc := { atKey with
  params := [[120]]
  body := .bin .andOp
    (.bin .andOp
      (.bin .eq (.una .typeOf (.var [120])) (.lit (.str (typeName (.str [])))))
      (.bin .gt (.prim .length [.var [120]]) (.lit zero)))
    (.bin .eq (.prim .textIndex [.var [120],.lit zero]) (.lit (.str [65]))) }

example : ECMA.read (Source.letters
    "export function f(x){return typeof x==='string'&&x.length>0&&x[0]==='A';}") =
    some [startsA] := by rfl'

private def expected : Value → Bool
  | .str (u :: _) => u == 65
  | _ => false

example (x : Value) (valid : x.Valid) : Text.Always [startsA] 0 [x] (.ok (.bool (expected x))) := by
  have cert : Text.Certified [startsA] :=
    ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  refine cert.always.mpr ⟨startsA,rfl,rfl,Text.red (n := 1) ?_⟩
  cases x
  case str s =>
    have positive := length_gt_ord s valid 0
    rw [zero_before] at positive
    change Eval.seq (binary .gt (.num (.fromBig s.length)) zero) (fun v =>
      Eval.right .andOp v (Eval.seq (Text.eval [atKey] 1 atKey [.str s,zero])
        (fun w => binary .eq w (.str [65])))) = _
    rw [above_zero,positive]
    cases s with
    | nil => rfl'
    | cons u us =>
      have pos : Text.Index zero 0 := (JSNumber.position_iff (.ord 0) 0).mp (by decide +kernel)
      rw [checked (u :: us) zero 0 pos (by simp)]
      change some (Except.ok (Value.bool ([u] == ([65] : List UInt16)))) =
        (some (.ok (.bool (u == 65))) : Eval.Answer)
      simp
  all_goals rfl'

private def run (x i : Value) := Text.eval [atKey] 1 atKey [x,i]
example : run (.str [0xd834,0xdd1e]) (.num .negZero) = some (.ok (.str [0xd834])) := by rfl'
example : run (.str [0xd834,0xdd1e]) (.big 1) = some (.ok (.str [0xdd1e])) := by rfl'
example : run (.str [0]) (.str [45,48]) = none := by rfl'
example : run (.str [0]) (.big (-1)) = none := by rfl'
example : run (.str [0]) (.big 9007199254740993) = none := by rfl'
example : run (.str [0]) (.num .nan) = none := by rfl'
example : run (.str [0]) (.num (.ord 0x7ff0000000000000)) = none := by rfl'
example : run (.str [0]) half = none := by rfl'
example : run (.big 1) zero = none := by rfl'
example : run (.str []) zero = none := by rfl'

example (p : Program) (ρ : Env) (k : Stack) (key : Value) (c : Completion) :
    ¬Text.CleanRun p (.eval ρ (.prim .textIndex [.lit (.str []),.lit key]) k) c := by
  rw [Text.CleanRun.index_literals_iff]
  simp

private def capture : Host Nat := fun _ count => (none,count+1)

-- This is an inherited lookup, not a local return of undefined.
example : Eval.eval [atKey] 1 atKey [.str [],zero] = some (.ok .undef) := by rfl'
example : Text.execute [atKey] capture 16 (start atKey [.str [],zero]) 0 =
    (.unsupported,1,[.args (atKey.enter [.str [],zero]) (.prim .textIndex) [zero,.str []] [] []]) :=
  by rfl'

-- Abrupt completion while evaluating the key prevents any later lookup.
private def abruptKey : Proc := {atKey with
  body := .prim .textIndex [.lit .null,.bin .div (.lit (.big 1)) (.lit (.big 0))]}
example : Text.CleanRun [abruptKey] (start abruptKey []) (.error .rangeError) :=
  Text.red (n := 1) (by rfl')

-- Nested reads in the key are checked before the outer read.
private def nested : Proc := {atKey with
  body := .prim .textIndex [.lit (.str [65]), .prim .textIndex [.lit (.str []),.lit zero]]}
example : Text.eval [nested] 1 nested [] = none := by rfl'

-- Optional chaining skips the read only for nullish receivers. The
-- ordinary source and JS models accept undefined on an empty string.
-- An inherited getter prevents proving host isolation for that input.
private def source := Source.letters
  "export function head(text:string|null):string|undefined{return text?.[0];}
   function head_ensures(text:string|null,result:string|undefined):boolean{return true;}"
private def emitted := Source.letters
  "export function head(text){return text?.[0];} function head_ensures(text,result){return true;}"
private def decls := (Source.declarationsOf source).getD []
private def program := (ECMA.read emitted).getD []
private def optional (v : Value) := program[0]?.bind fun f => Text.eval program 2 f [v]

example : Source.Scalar.judge source decls 0 1 [.union (.str [])] = some .accepted := by rfl'
example : (program[0]?.bind fun f => Eval.eval program 2 f [.str []]) =
    some (.ok .undef) := by rfl'
example : optional (.str []) = none := by rfl'
example : optional .null = some (.ok .undef) := by rfl'
example : optional (.str [65]) = some (.ok (.str [65])) := by rfl'

end ECMA.Purity.TextIndexTests
