import Assertions
import EcmaOperatorLaws

namespace ECMA.Assertions
open Primitive

theorem nullish_eq (v : Value) :
    binary .looseEq v .null = some (.ok (.bool ((Input.prim v).missing .either))) :=
  (loose_nullish v).1

end ECMA.Assertions
