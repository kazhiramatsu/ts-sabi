import Value

/- Observations used by both the generic type checker and the JS
   interpreter. A return-type proof need not import the interpreter. -/
namespace ECMA
open Primitive

-- 7.1.2 ToBoolean. Every Symbol is truthy, including identity zero.
def truthy : Value → Bool
  | .undef | .null | .num .nan | .num .negZero => false
  | .num (.ord n) | .big n => n != 0
  | .bool b => b
  | .str s => !s.isEmpty
  | .sym _ => true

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

-- 7.2.14. Number equality has a distinct rule for NaN and signed zero.
def strict : Value → Value → Bool
  | .num x, .num y => x.eq y
  | .big x, .big y => x == y
  | .bool x, .bool y => x == y
  | .str x, .str y => x == y
  | .sym x, .sym y => x == y
  | .null, .null | .undef, .undef => true
  | _, _ => false

end ECMA
