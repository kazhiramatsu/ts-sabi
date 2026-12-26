import EcmaArraySparseRules

namespace ECMA.Arrays.Sparse.Tests
open Primitive
set_option maxRecDepth 8000
set_option exponentiation.threshold 4096

private def xs := State.dense [.big 7, .big 8, .big 9, .big 10]
private def pinned := xs.pin (.nat 1)
private def shrink := pinned.resize 0 true

-- Higher elements disappear before deletion fails on the pinned index.
example : shrink.error = some .typeError ∧ shrink.state.length = 2 ∧
    shrink.state.writable = false ∧ shrink.state.has (.nat 2) = false ∧
    shrink.state.has (.nat 3) = false ∧ shrink.state.get (.nat 1) = .big 8 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example : Deletes 0 true pinned 4 shrink :=
  resize_deletes ((dense_valid _ (by decide)).pin _) rfl (Nat.zero_le _) true

-- Defining a value at a hole makes it present even when it is undefined.
private def extended := (xs.write (.nat 6) .undef).state
example : extended.length = 7 ∧ extended.has (.nat 5) = false ∧
    extended.has (.nat 6) = true ∧ extended.get (.nat 5) = extended.get (.nat 6) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : (extended.erase (.nat 6)).state.length = 7 ∧
    (extended.erase (.nat 6)).state.has (.nat 6) = false := ⟨rfl, rfl⟩

example : ((xs.resize 1).state.resize 4).state.has (.nat 2) = false := by rfl

private def boundary := (xs.write (.nat 4294967295) (.big 6)).state
example : boundary.length = 4 ∧ (boundary.resize 0).state.get (.nat 4294967295) = .big 6 :=
  ⟨rfl, rfl⟩
example : (xs.write (.nat 4294967294) .null).state.length = 4294967295 := by rfl
example : (xs.write (.numeric .negZero) (.bool false)).state.get (.nat 0) = .bool false := by rfl'
example : (xs.write (.numeric .nan) .null).state.length = 4 := by rfl

private def nonextensible := { xs with extensible := false }
example : (nonextensible.write (.nat 0) .null).error = none := by rfl
example : (nonextensible.write (.nat 4) .null).error = some .typeError := by rfl
example : (nonextensible.resize 8).state.length = 8 := by rfl

private def fixed := { xs with writable := false }
example : (fixed.write (.nat 3) .undef).error = none := by rfl
example : (fixed.write (.nat 4) .undef).error = some .typeError := by rfl
example : (fixed.erase (.nat 3)).error = none := by rfl
example : (fixed.assignLength (.fromBig 4)).error = some .typeError := by rfl
example : (fixed.assignLength .nan).error = some .typeError := by rfl
example : (fixed.defineLength .nan false).error = some .rangeError := by rfl
example : (xs.assignLength .negZero).state.length = 0 := by rfl'
example : (xs.assignLength (.ord 0x3fe0000000000000)).error = some .rangeError := by rfl'
example : (xs.assignLength (.fromBig 4294967296)).error = some .rangeError := by rfl'
example : (xs.assignPrimitive (.big 1)).map Completion.error = some (some .typeError) := by rfl
example : (xs.assignPrimitive (.sym 0)).map Completion.error = some (some .typeError) := by rfl
example : (xs.assignPrimitive .undef).map Completion.error = some (some .rangeError) := by rfl
example : (xs.assignPrimitive .null).map (fun out => out.state.length) = some 0 := by rfl'
example : (xs.assignPrimitive (.bool true)).map (fun out => out.state.length) = some 1 := by rfl'

end ECMA.Arrays.Sparse.Tests
