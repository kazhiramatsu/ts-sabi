import EcmaArray
import ScalarSequence
import Effects

/- The typed checker treats a missing bracket key as a safety failure.
   JavaScript returns undefined. The at method has no such safety check.
   Only the element embedding depends on a TS type. Runtime property and
   relative indexing operate on raw lists of primitive JS values. -/
namespace ECMA.Arrays
open Primitive Source Source.Scalar

section Generic
variable {α : Type} (box : α → Value) (xs : List α)

theorem property_map (bound : xs.length < NativeArray.limit) (i : JSNumber) :
    property? (xs.map box) i = (i.index?.bind fun n => xs[n]?).map box := by
  rw [property_eq _ (by simpa using bound)]
  cases i.index? <;> simp

theorem relative_map (bound : xs.length < NativeArray.limit) (i : JSNumber) :
    relative? (xs.map box) i = (Offset.at? xs i.offset).map box := by
  rw [relative_eq _ (by simpa using bound)]
  cases i.offset with
  | below | above => rfl
  | integer j =>
    simp only [Offset.at?, List.length_map, List.getElem?_map]
    split <;> rfl

theorem size_map : size (xs.map box) = JSNumber.fromBig xs.length := by simp [size]

variable [Inhabited α]

omit [Inhabited α] in
private theorem checked_map (o : Option α) :
    (Outcome.checked .bounds o).map box = Outcome.checked .bounds (o.map box) := by
  cases o <;> rfl

theorem number_term (bound : xs.length < NativeArray.limit) (i : JSNumber) :
    ((Term.byNumber (Term.ret xs) (Term.ret i)).execute.map box) =
      Outcome.checked .bounds (property? (xs.map box) i) := by
  rw [Term.execute_byNumber, Term.execute_ret, Term.execute_ret, property_map _ _ bound]
  exact checked_map box _

theorem literal_term (bound : xs.length < NativeArray.limit) (i : Nat) (small : i ≤ 2 ^ 53) :
    ((Term.atIndex (Term.ret xs) i).execute.map box) =
      Outcome.checked .bounds (property? (xs.map box) (.fromBig i)) := by
  rw [Term.execute_atIndex, Term.execute_ret, property_map _ _ bound, JSNumber.length_index i small]
  exact checked_map box _

theorem end_term (bound : xs.length < NativeArray.limit) (k : Nat) (small : k ≤ 2 ^ 53) :
    ((Term.fromEnd (Term.ret xs) k).execute.map box) = Outcome.checked .bounds
      (property? (xs.map box) ((size (xs.map box)).sub (.fromBig k))) := by
  have limit : xs.length ≤ 2 ^ 53 := by unfold NativeArray.limit at bound; omega
  rw [Term.execute_fromEnd, Term.execute_ret, property_map _ _ bound, size_map,
    JSNumber.difference_index xs.length k limit small]
  simp only [Except.bind, checked_map]
  split <;> rfl

omit [Inhabited α] in
theorem at_term (bound : xs.length < NativeArray.limit) (i : JSNumber) :
    (Term.unary (Term.binary (Term.ret xs) (Term.ret i)
      (fun vs k => Offset.at? vs k.offset))
        (fun hit => match hit with | some x => box x | none => .undef)).execute =
      .ok (run (xs.map box) (.atIndex i)) := by
  rw [Term.execute_unary, Term.execute_binary, Term.execute_ret, Term.execute_ret,
    run, relative_map _ _ bound]
  simp only [Except.bind, Except.map]
  cases Offset.at? xs i.offset <;> rfl

end Generic

def observe (t : Option (Typed Unit)) : Option (Except Fault Value) := do
  let scalar ← (← t).boxed
  return (scalar ()).execute

def recover : Except Fault Value → Option Value
  | .ok v => some v
  | .error .bounds => some .undef
  | .error _ => none

theorem recover_checked (o : Option Value) :
    recover (Outcome.checked .bounds o) = some (o.getD .undef) := by
  cases o <;> rfl

variable {e : Element} {ops : PrimitiveOps e.carrier} {xs : List e.carrier}

theorem packed_valid (tag : e.ops = some ops) (legal : e.accepts xs) :
    Valid (xs.map ops.box) := by
  refine ⟨by rw [List.length_map]; exact e.bounded xs legal, ?_⟩
  intro v mem
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
  cases e <;> rw [Element.ops] at tag <;> cases tag
  · trivial
  · trivial
  · exact legal.2 x h
  · exact legal.2 x h

def typedLength (e : Element) (xs : List e.carrier) : Option (Typed Unit) :=
  (Typed.sequence (.array e (fun _ => Term.ret xs))).map Sequence.size

def typedIndex (e : Element) (xs : List e.carrier) (i : JSNumber) : Option (Typed Unit) :=
  access (.var [1]) (.var [2]) (.array e (fun _ => Term.ret xs)) (.num (fun _ => Term.ret i))

def typedAt (e : Element) (xs : List e.carrier) (i : JSNumber) : Option (Typed Unit) :=
  method (.array e (fun _ => Term.ret xs)) (letters "at") [.num (fun _ => Term.ret i)]

theorem typed_length (ops : PrimitiveOps e.carrier) (xs : List e.carrier) :
    observe (typedLength e xs) = some (.ok (run (xs.map ops.box) .length)) := by
  rw [run, size_map]
  rfl

theorem typed_index (tag : e.ops = some ops) (legal : e.accepts xs) (i : JSNumber) :
    observe (typedIndex e xs i) =
      some (Outcome.checked .bounds (property? (xs.map ops.box) i)) := by
  rw [← number_term ops.box xs (e.bounded xs legal)]
  cases e <;> rw [Element.ops] at tag <;> cases tag <;> exact congrArg some (Term.execute_unary ..)

theorem typed_at (tag : e.ops = some ops) (legal : e.accepts xs) (i : JSNumber) :
    observe (typedAt e xs i) = some (.ok (run (xs.map ops.box) (.atIndex i))) := by
  rw [← at_term ops.box xs (e.bounded xs legal)]
  cases e <;> rw [Element.ops] at tag <;> cases tag <;> rfl'

def typedRead (e : Element) (xs : List e.carrier) : Read → Option (Typed Unit)
  | .length => typedLength e xs
  | .index i => typedIndex e xs i
  | .atIndex i => typedAt e xs i

-- The only change of observation allowed here is the documented
-- bracket bounds check. No other fault can manufacture undefined.
theorem typed_correspondence (tag : e.ops = some ops) (legal : e.accepts xs)
    (q : Read) (v : Value) :
    Reads (xs.map ops.box) q v ↔
      (observe (typedRead e xs q)).bind recover = some v := by
  rw [reads_iff (packed_valid tag legal).1]
  cases q with
  | length =>
    rw [typedRead, typed_length ops]
    exact (Option.some.injEq ..).symm.to_iff
  | index i =>
    rw [typedRead, typed_index tag legal, Option.bind_some, recover_checked, run]
    exact (Option.some.injEq ..).symm.to_iff
  | atIndex i =>
    rw [typedRead, typed_at tag legal]
    exact (Option.some.injEq ..).symm.to_iff

theorem typed_bounds (tag : e.ops = some ops) (legal : e.accepts xs) (i : JSNumber) :
    observe (typedIndex e xs i) = some (.error .bounds) ↔ i.inBounds xs.length = false := by
  rw [typed_index tag legal, property_map _ _ (e.bounded xs legal)]
  cases key : i.index? with
  | none =>
    have bad : i.inBounds xs.length = false := by
      rw [← Bool.not_eq_true, JSNumber.bounds_iff]
      simp [← JSNumber.position_iff, key]
    rw [bad]
    simp [Outcome.checked]
  | some n =>
    have equivalence : i.inBounds xs.length = true ↔ n < xs.length := by
      rw [JSNumber.bounds_iff]
      simp [← JSNumber.position_iff, key]
    by_cases inside : n < xs.length
    · rw [equivalence.mpr inside]
      simp [inside, Outcome.checked]
    · have bad := Bool.eq_false_iff.mpr (mt equivalence.mp inside)
      rw [bad]
      simp [List.getElem?_eq_none (Nat.le_of_not_gt inside), Outcome.checked]

end ECMA.Arrays
