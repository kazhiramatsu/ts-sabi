import ScalarSyntax
import NativeText
import BigBits
import NumberBits

/- Primitive operations for the untyped evaluator. The inputs are actual
   values. Dispatch uses their run-time tags and never a TS signature.
   An unsupported conversion or an out-of-model string has no rule (none).
   A thrown ECMAScript error is a defined completion (some (.error …)).
   Section numbers refer to ECMA-262, 16th edition (2025). -/
namespace ECMA
open Primitive Source.Scalar

inductive Error where
  | rangeError | typeError | referenceError
  deriving DecidableEq, Repr

inductive Unary where
  | neg | not | typeOf | bitNot | pos | inc | dec | numeric
  deriving DecidableEq, Repr

-- 7.1.2 ToBoolean. Every Symbol is truthy, including identity zero.
def truthy : Value → Bool
  | .undef | .null | .num .nan | .num .negZero => false
  | .num (.ord n) | .big n => n != 0
  | .bool b => b
  | .str s => !s.isEmpty
  | .sym _ => true

-- 13.13.1. Some true returns the original left operand. Some false
-- delegates the entire result to the right operand. None means eager.
def short (op : Binary) (l : Value) : Option Bool :=
  match op with
  | .andOp => some (!truthy l)
  | .orOp => some (truthy l)
  | .coalesce => some (match l with | .null | .undef => false | _ => true)
  | _ => none

-- 13.5.3. Only the primitive values reach this operation.
def typeName (v : Value) : List UInt16 :=
  let name := match v with
    | .undef => "undefined"
    | .null => "object"
    | .bool _ => "boolean"
    | .big _ => "bigint"
    | .num _ => "number"
    | .str _ => "string"
    | .sym _ => "symbol"
  name.toList.map (fun c => c.toNat.toUInt16)

-- 7.1.4. StringToNumber is outside this fragment. BigInt and Symbol
-- are handled separately by the caller before this conversion.
def number? : Value → Option JSNumber
  | .num x => some x
  | .null | .bool false => some (.ord 0)
  | .bool true => some (.ord 0x3ff0000000000000)
  | .undef => some .nan
  | _ => none

def unary (op : Unary) (v : Value) : Option (Except Error Value) :=
  match op with
  | .not => some (.ok (.bool (!truthy v)))
  | .typeOf => some (.ok (.str (typeName v)))
  | .numeric => match v with
    | .big n => some (.ok (.big n))
    | .sym _ => some (.error .typeError)
    | _ => (number? v).map fun x => .ok (.num x)
  | .inc => match v with
    | .big n => some (.ok (.big (n + 1)))
    | .sym _ => some (.error .typeError)
    | _ => (number? v).map fun x => .ok (.num (x.add (JSNumber.fromBig 1)))
  | .dec => match v with
    | .big n => some (.ok (.big (n - 1)))
    | .sym _ => some (.error .typeError)
    | _ => (number? v).map fun x => .ok (.num (x.sub (JSNumber.fromBig 1)))
  | .pos => match v with
    | .big _ | .sym _ => some (.error .typeError)
    | _ => (number? v).map fun x => .ok (.num x)
  | .bitNot => match v with
    | .big z => some (.ok (.big (JSBigInt.complement z)))
    | .sym _ => some (.error .typeError)
    | _ => (number? v).map fun x => .ok (.num x.bitNot)
  | .neg => match v with
    | .big z => some (.ok (.big (-z)))
    | .sym _ => some (.error .typeError)
    | _ => (number? v).map fun x => .ok (.num x.neg)

-- 7.2.14. Number equality has a distinct rule for NaN and signed zero.
def strict : Value → Value → Bool
  | .num x, .num y => x.eq y
  | .big x, .big y => x == y
  | .bool x, .bool y => x == y
  | .str x, .str y => x == y
  | .sym x, .sym y => x == y
  | .null, .null | .undef, .undef => true
  | _, _ => false

-- 7.2.13. Includes nullish comparisons against arbitrary primitives.
def loose (x y : Value) : Option Bool :=
  match x, y with
  | .null, .undef | .undef, .null => some true
  | .null, _ | .undef, _ | _, .null | _, .undef | .sym _, _ | _, .sym _ =>
    some (strict x y)
  | .big _, .big _ | .str _, .str _ => some (strict x y)
  | _, _ => do some ((← number? x).eq (← number? y))

-- 6.1.6.2.5 and 6.1.6.2.6 truncate toward zero even for opposite signs.
def bigOp (op : Binary) (x y : Int) : Option (Except Error Value) :=
  match op with
  | .add => some (.ok (.big (x + y)))
  | .sub => some (.ok (.big (x - y)))
  | .mul => some (.ok (.big (x * y)))
  | .power => some (if y < 0 then .error .rangeError else .ok (.big (x ^ y.toNat)))
  | .ushr => some (.error .typeError)
  | .bitAnd => some (.ok (.big (JSBigInt.band x y)))
  | .bitOr => some (.ok (.big (JSBigInt.bor x y)))
  | .bitXor => some (.ok (.big (JSBigInt.bxor x y)))
  | .shl => some (.ok (.big (JSBigInt.shl x y)))
  | .shr => some (.ok (.big (JSBigInt.shr x y)))
  | .div => some (if y = 0 then .error .rangeError else .ok (.big (x.tdiv y)))
  | .rem => some (if y = 0 then .error .rangeError else .ok (.big (x.tmod y)))
  | .lt => some (.ok (.bool (decide (x < y))))
  | .le => some (.ok (.bool (decide (x ≤ y))))
  | .gt => some (.ok (.bool (decide (x > y))))
  | .ge => some (.ok (.bool (decide (x ≥ y))))
  | _ => none

-- Binary64 arithmetic reuses the bit-level primitives. Reversing the
-- arguments of ≤, rather than negating <, matters for unordered values.
def numberOp (op : Binary) (x y : JSNumber) : Option (Except Error Value) :=
  match op with
  | .add => some (.ok (.num (x.add y)))
  | .sub => some (.ok (.num (x.sub y)))
  | .mul => some (.ok (.num (x.mul y)))
  | .div => some (.ok (.num (x.div y)))
  | .rem => some (.ok (.num (x.rem y)))
  | .bitAnd => some (.ok (.num (x.bitAnd y)))
  | .bitOr => some (.ok (.num (x.bitOr y)))
  | .bitXor => some (.ok (.num (x.bitXor y)))
  | .shl => some (.ok (.num (x.shl y)))
  | .shr => some (.ok (.num (x.shr y)))
  | .ushr => some (.ok (.num (x.ushr y)))
  | .lt => some (.ok (.bool (x.lt y)))
  | .le => some (.ok (.bool (x.le y)))
  | .gt => some (.ok (.bool (y.lt x)))
  | .ge => some (.ok (.bool (y.le x)))
  | _ => none

-- 6.1.4 and 7.2.12. Compare sequences of code units and retain lone
-- surrogates. No assumption about an engine's allocation limit is made.
def textOp (op : Binary) (x y : List UInt16) : Option (Except Error Value) :=
  match op with
  | .add => if x.length + y.length < JSText.limit then some (.ok (.str (x ++ y))) else none
  | .lt => some (.ok (.bool (decide (x < y))))
  | .le => some (.ok (.bool (decide (x ≤ y))))
  | .gt => some (.ok (.bool (decide (x > y))))
  | .ge => some (.ok (.bool (decide (x ≥ y))))
  | _ => none

-- 13.15.3. Mixing Number and BigInt is an error for arithmetic.
-- Relational comparisons do not have that restriction.
def binary (op : Binary) (l r : Value) : Option (Except Error Value) :=
  match op with
  | .eq => some (.ok (.bool (strict l r)))
  | .ne => some (.ok (.bool (!strict l r)))
  | .looseEq => (loose l r).map fun b => .ok (.bool b)
  | .looseNe => (loose l r).map fun b => .ok (.bool (!b))
  | .andOp | .orOp | .coalesce => none
  | _ => match l, r with
    | .big x, .big y => bigOp op x y
    | .str x, .str y => textOp op x y
    | .sym _, _ | _, .sym _ => some (.error .typeError)
    | .str _, _ | _, .str _ => none
    | .big _, _ | _, .big _ => match op with
      | .lt | .le | .gt | .ge => none
      | _ => some (.error .typeError)
    | _, _ => do numberOp op (← number? l) (← number? r)

end ECMA
