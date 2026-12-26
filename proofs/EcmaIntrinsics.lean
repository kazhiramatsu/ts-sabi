import EcmaOperatorLaws
import Integral
import Extremum
import Membership
import CodePoint
import TextBoundary
import LastIndex

/- Standard built-in functions on primitive arguments, after the callee
   and all argument expressions have been evaluated. Numbered sections
   refer to ECMA-262 (2025). Calls with 'new', object coercion and numeric
   conversions of strings have no rule in this fragment. -/
namespace ECMA
open Primitive

inductive Intrinsic where
  | objectIs | boolean | isNaN | isFinite | isInteger | isSafeInteger
  | abs | floor | ceil | trunc | round | max | min | number | bigInt
  | length | sign
  | textReceiver | charAt | textAt | charCodeAt | codePointAt
  | includes | startsWith | endsWith | indexOf | lastIndexOf | slice | substring | concat | textIndex | sequence
  deriving DecidableEq, Repr

namespace Intrinsic

-- 20.1.2.15 SameValue distinguishes signed zeros and equates NaNs.
@[simp] def same : Value → Value → Bool
  | .num x, .num y => x.same y
  | x, y => strict x y

-- 21.1.2.2–5 These predicates never coerce non-number arguments.
@[simp] def test (f : JSNumber → Bool) : Value → Bool
  | .num x => f x
  | _ => false

-- 21.1.1.1 Number() defaults to +0. An explicit undefined gives NaN.
-- This explicit conversion accepts BigInt, unlike ToNumber for Math.
@[simp] def convertNumber : List Value → Option (Except Error Value)
  | [] => some (.ok (.num (.ord 0)))
  | .big x :: _ => some (.ok (.num (.fromBig x)))
  | .sym _ :: _ => some (.error .typeError)
  | x :: _ => (number? x).map fun n => .ok (.num n)

-- 21.2.1.1 and 7.1.13. A Number must be integral, even outside the
-- safe-integer range. For strings the lexical conversion may throw a
-- SyntaxError. Leave it unsupported instead of guessing an answer.
@[simp] def convertBig : Value → Option (Except Error Value)
  | .num n => some (if n.isInteger then .ok (.big n.asInt) else .error .rangeError)
  | .big n => some (.ok (.big n))
  | .bool b => some (.ok (.big (if b then 1 else 0)))
  | .str _ => none
  | .sym _ | .null | .undef => some (.error .typeError)

-- Primitive ToNumber (7.1.4), followed by the selected Math operation.
@[simp] def math (f : JSNumber → JSNumber) : Value → Option (Except Error Value)
  | .big _ | .sym _ => some (.error .typeError)
  | v => (number? v).map fun x => .ok (.num (f x))

-- 21.3.2.25–26. Combine already converted numbers, but always process
-- the remaining arguments. Even after NaN a later conversion may throw.
-- The fold separates an empty list from a first argument, giving the
-- correct infinite bound for zero arguments.
@[simp] def extremes (high : Bool) : Option JSNumber → List Value → Option (Except Error Value)
  | acc, [] => some (.ok (.num (acc.getD (JSNumber.bound high))))
  | _, .big _ :: _ | _, .sym _ :: _ => some (.error .typeError)
  | acc, x :: xs => do
    let n ← number? x
    let next := match acc with
      | none => n
      | some old => JSNumber.extreme high old n
    extremes high (some next) xs

-- 22.1.4.1. String indexing counts UTF-16 code units. Property access
-- on undefined or null fails before there is a value to read.
@[simp] def stringLength : List Value → Option (Except Error Value)
  | [.str units] => some (.ok (.num (.fromBig units.length)))
  | [.undef] | [.null] => some (.error .typeError)
  | [_] => some (.ok .undef)
  | _ => none

/- Direct String.prototype calls assume the original built-in methods
   and the unmodified primitive prototype chains. No property getters,
   objects, or RegExp arguments are admitted. The reader inserts an
   inner textReceiver call at GetValue (§13.3.6.1) before the arguments.
   A non-nullish primitive with no such method is non-callable only
   after argument evaluation (§13.3.6.2). -/
abbrev TextAnswer := Option (Except Error Value)

@[simp] def checkReceiver : List Value → TextAnswer
  | [.null] | [.undef] => some (.error .typeError)
  | [v] => some (.ok v)
  | _ => none

-- ToIntegerOrInfinity (§7.1.5) on the supported ToNumber domain.
-- JSNumber.offset handles NaN, negative zero, fractions and infinities.
@[simp] def withPosition (v : Value) (k : JSNumber → TextAnswer) : TextAnswer :=
  match v with
  | .big _ | .sym _ => some (.error .typeError)
  | _ => (number? v).bind k

-- slice, substring and endsWith default an undefined end to the length.
@[simp] def withEnd (v : Value) (k : Offset → TextAnswer) : TextAnswer :=
  match v with
  | .undef => k .above
  | _ => withPosition v (fun n => k n.offset)

-- ToString (§7.1.17) for strings, BigInts, booleans, nullish values
-- and numbers with exact short renderings. Safe integers always use
-- decimal notation. Both signs of zero render as "0". Other finite
-- numbers need a shortest-round-trip printer and have no rule here.
private def asciiUnits (s : String) : JSText.Units :=
  s.toList.map (fun c => c.toNat.toUInt16)

@[simp] def textUnits : Value → Option JSText.Units
  | .str s => some s
  | .undef => some (asciiUnits "undefined")
  | .null => some (asciiUnits "null")
  | .bool b => some (asciiUnits (if b then "true" else "false"))
  | .big z =>
    let s := asciiUnits (toString z)
    if JSText.Valid s then some s else none
  | .num .nan => some (asciiUnits "NaN")
  | .num n =>
    if n.isSafeInteger then some (asciiUnits (toString n.asInt))
    else if n = .ord 0x7ff0000000000000 then some (asciiUnits "Infinity")
    else if n = .ord (-0x7ff0000000000000) then some (asciiUnits "-Infinity")
    else none
  | .sym _ => none

@[simp] def withText (v : Value) (k : JSText.Units → TextAnswer) : TextAnswer :=
  match v with
  | .sym _ => some (.error .typeError)
  | _ => (textUnits v).bind k

-- Check every intermediate string against the ECMAScript length limit.
@[simp] def concatenate (s : JSText.Units) : List Value → TextAnswer
  | [] => some (.ok (.str s))
  | a :: as => withText a fun t =>
    if JSText.Valid (s ++ t) then concatenate (s ++ t) as else none

-- §22.1.3. UTF-16 operations intentionally preserve unpaired surrogates.
-- lastIndexOf differs from indexOf on NaN (including omitted position).
@[simp] def textBody (op : Intrinsic) (s : JSText.Units) (args : List Value) : TextAnswer :=
  let x := args.headD .undef
  let y := args.tail.headD .undef
  match op with
  | .charAt => withPosition x fun n => some (.ok (.str (JSText.charAt s n)))
  | .textAt => withPosition x fun n =>
    some (.ok (((Offset.at? s n.offset).map fun c => Value.str [c]).getD .undef))
  | .charCodeAt => withPosition x fun n => some (.ok (.num (JSText.charCodeAt s n)))
  | .codePointAt => withPosition x fun n =>
    some (.ok (((JSText.codePointAt s n).map Value.num).getD .undef))
  | .includes => withText x fun p => withPosition y fun n =>
    some (.ok (.bool (JSText.indexOf s p n.offset).isSome))
  | .startsWith => withText x fun p => withPosition y fun n =>
    some (.ok (.bool (JSText.startsAt s p n.offset)))
  | .endsWith => withText x fun p => withEnd y fun k =>
    some (.ok (.bool (JSText.endsAt s p k)))
  | .indexOf => withText x fun p => withPosition y fun n =>
    some (.ok (.num (Locate.indexNumber (JSText.indexOf s p n.offset))))
  | .lastIndexOf => withText x fun p => withPosition y fun n =>
    some (.ok (.num (Locate.indexNumber (JSText.lastIndexOf s p n.lastOffset))))
  | .slice => withPosition x fun a => withEnd y fun b =>
    some (.ok (.str (Offset.slice s a.offset b)))
  | .substring => withPosition x fun a => withEnd y fun b =>
    some (.ok (.str (Offset.substring s a.offset b)))
  | .concat => concatenate s args
  | _ => none

@[simp] def textCall (op : Intrinsic) : List Value → TextAnswer
  | [] => none
  | .str s :: args => textBody op s args
  | _ :: _ => some (.error .typeError)

-- Computed access (§13.3.3) first evaluates both operands, then
-- GetValue checks the receiver. StringGetOwnProperty (§10.4.3.5)
-- observes an integral position, never a relative or truncated index.
-- The property key of the Number -0 is "0". String or Symbol keys
-- can designate arbitrary properties and are outside this rule.
@[simp] def indexed : List Value → TextAnswer
  | [.null, _] | [.undef, _] => some (.error .typeError)
  | [.str s, .num n] => some (.ok (if n.inBounds s.length then
      .str [s[n.ordinal]?.getD default] else .undef))
  | [.str s, .big z] => some (.ok (if 0 ≤ z ∧ z.toNat < s.length then
      .str [s[z.toNat]?.getD default] else .undef))
  | [_, .num _] | [_, .big _] | [_, .bool _] | [_, .undef] | [_, .null] => some (.ok .undef)
  | _ => none

end Intrinsic

-- Ignored arguments were evaluated by the caller. Their absence here
-- cannot suppress an exception in an argument expression.
@[simp] def native (op : Intrinsic) (args : List Value) : Option (Except Error Value) :=
  let x := args.headD .undef
  match op with
  | .objectIs => some (.ok (.bool (Intrinsic.same x (args.tail.headD .undef))))
  | .boolean => some (.ok (.bool (truthy x)))
  | .isNaN => some (.ok (.bool (Intrinsic.test JSNumber.isNaN x)))
  | .isFinite => some (.ok (.bool (Intrinsic.test JSNumber.isFinite x)))
  | .isInteger => some (.ok (.bool (Intrinsic.test JSNumber.isInteger x)))
  | .isSafeInteger => some (.ok (.bool (Intrinsic.test JSNumber.isSafeInteger x)))
  | .abs => Intrinsic.math JSNumber.absolute x
  | .floor => Intrinsic.math (JSNumber.toIntegral .floor) x
  | .ceil => Intrinsic.math (JSNumber.toIntegral .ceil) x
  | .trunc => Intrinsic.math (JSNumber.toIntegral .trunc) x
  | .round => Intrinsic.math (JSNumber.toIntegral .nearest) x
  | .sign => Intrinsic.math JSNumber.signum x
  | .max => Intrinsic.extremes true none args
  | .min => Intrinsic.extremes false none args
  | .number => Intrinsic.convertNumber args
  | .bigInt => Intrinsic.convertBig x
  | .length => Intrinsic.stringLength args
  | .textReceiver => Intrinsic.checkReceiver args
  | .textIndex => Intrinsic.indexed args
  -- §13.16.1 GetValue is evaluated for every operand before dispatch.
  | .sequence => args.getLast?.map Except.ok
  | .charAt | .textAt | .charCodeAt | .codePointAt | .includes | .startsWith
  | .endsWith | .indexOf | .lastIndexOf | .slice | .substring | .concat =>
    Intrinsic.textCall op args

end ECMA
