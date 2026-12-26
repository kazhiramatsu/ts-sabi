import ProjectProgram

namespace ProjectAuditTests
open Source Source.Project

private def file (name imports body : String) : Module :=
  ⟨letters name, letters (imports ++ "\n" ++ body), (letters imports).length⟩

-- The entry imports only the postcondition. In the entry, Array(x)
-- constructs a singleton for a bigint x. The private function in lib
-- constructs a pair instead. Flattening these modules must be rejected.
private def hidden := [
  file "lib" ""
    "function Array(x: bigint): readonly bigint[] { return [x, x]; }
     export function Array_ensures(x: bigint, r: readonly bigint[]): boolean { return r.length === 2; }",
  file "entry" "import {Array_ensures} from './lib.js';"
    "export function f(x: bigint): boolean { return [...Array(x)].length === 2; }
     function f_ensures(x: bigint, r: boolean): boolean { return r; }"]

-- The imports themselves are valid. The three dots before Array do
-- not introduce a property access, so the call needs a visible binding.
example : Linked hidden (letters "entry") := by decide +kernel
private theorem hidden_edge :
    declaredCalls (assemble hidden) (declarations hidden) = some [(2, 0)] := by decide +kernel

private theorem reject {ms : List Module} {entry : List Nat} {edge : Nat × Nat}
    (calls : declaredCalls (assemble ms) (declarations ms) = some [edge])
    (blocked : ¬ Accessible ms edge) :
    ¬ Checked ms entry (assemble ms) (declarations ms) := by
  intro ok
  obtain ⟨edges, read, visible⟩ := ok.calls
  rw [calls] at read
  cases read
  exact blocked (visible edge List.mem_cons_self)

example : ¬ Checked hidden (letters "entry") (assemble hidden) (declarations hidden) :=
  reject hidden_edge (by decide +kernel)

-- A real import supports spread calls. Count the two direct calls to
-- concat, while ignoring the array method with the same name.
private def imported := [
  file "lib" ""
    "export function concat(x: bigint): readonly bigint[] { return [x, x]; }
     function concat_ensures(x: bigint, r: readonly bigint[]): boolean { return r.length === 2; }",
  file "entry" "import {concat} from './lib.js';"
    "export function f(x: bigint): boolean { return [...concat(x).concat(concat(x))].length === 4; }
     function f_ensures(x: bigint, r: boolean): boolean { return r; }"]

example : declaredCalls (assemble imported) (declarations imported) = some [(2, 0), (2, 0)] := by
  decide +kernel
private theorem imported_calls : callsMatch (assemble imported) (declarations imported)
    ⟨[0, 1, 2, 3], [(2, 0)], []⟩ = true := by decide +kernel

example : Checked imported (letters "entry") (assemble imported) (declarations imported) := by
  refine ⟨?_, rfl, ?_, ?_, rfl, ?_, ⟨(library imported).getD [], ?_, ?_, ?_⟩, ?_,
    accessible_calls imported_calls ?_⟩
  all_goals decide +kernel

-- The private alias in lib must not redefine the built-in Date type of
-- the entry. Both files type-check independently and the only call is
-- visible. The per-file read must still disagree with the joined read.
private def capturedType := [
  file "lib" ""
    "type Date = bigint;
     export function visible(x: boolean): boolean { return x; }
     function visible_ensures(x: boolean, r: boolean): boolean { return x === r; }",
  file "entry" "import {visible} from './lib.js';"
    "export function f(x: Date): boolean { return visible(true); }
     function f_ensures(x: Date, r: boolean): boolean { return r; }"]

example : Linked capturedType (letters "entry") := by decide +kernel
example : Accessible capturedType (2, 0) := by decide +kernel
example : ¬ Checked capturedType (letters "entry") (assemble capturedType)
    (declarations capturedType) := by
  intro ok
  have mismatch : library capturedType ≠
      Scalar.library (assemble capturedType) (declarations capturedType) := by decide +kernel
  exact mismatch ok.library_eq

end ProjectAuditTests
