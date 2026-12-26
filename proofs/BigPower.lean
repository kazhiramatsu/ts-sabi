import Translation
import Execution

namespace Term

-- After the two operand evaluations, a negative BigInt exponent raises
-- RangeError. This fault remains distinct from a failing subexpression.
@[simp] def power (x y : Term Int) : Term Int :=
  x.bind fun a => y.bind fun b =>
    if b < 0 then fail .exponent else ret (a ^ b.toNat)

theorem power_result (x y : Int) :
    (power (ret x) (ret y)).execute =
      if y < 0 then .error .exponent else .ok (x ^ y.toNat) := by
  by_cases h : y < 0 <;> simp [power, execute, Outcome.observe, h]

theorem power_zero_zero : (power (ret 0) (ret 0)).execute = .ok 1 := by rfl

theorem power_first_fault {x : Term Int} (y : Term Int) {fault : Fault}
    (h : x.execute = .error fault) : (power x y).execute = .error fault := by
  rw [power, execute_bind, h]
  rfl

end Term
