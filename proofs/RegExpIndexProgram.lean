import RegExpIndexExact
import RegExpIndexHeap

namespace ECMA.RegExp.Index
open JSText

open Objects

/- After constructing the fresh RegExp and assigning the given start,
   every test is an ordinary lookup and a strict Set on the same instance.
   Reading lastIndex through an alias sees the proven return value. -/
theorem Corresponds.heap {ts js : List Nat} {f : File} (pair : Corresponds ts js f)
    (xs : Units) (start : JSNumber) (s : Heap) (x : Ref) (hooks : Hooks)
    (initial : (s x).own indexKey = some (Cell.descriptor ⟨start,true⟩)) :
    ∃ final b events,
      f.matcher.invokeMany hooks x xs f.moreCalls s = some ⟨final, .ok b, events⟩ ∧
      (f.execute xs start).result = .ok b ∧ events.length = f.moreCalls + 1 ∧
      ordinaryGet hooks 1 x indexKey (.ref x) final =
        some ⟨final,.ok (.prim (.num (f.returned xs start))),[]⟩ ∧
      (∀ y, y ≠ x → final y = s y) ∧
      (∀ k, k ≠ indexKey → (final x).own k = (s x).own k) := by
  obtain ⟨final,b,events,run,result,count,own,refs,keys⟩ :=
    f.matcher.heap_series hooks xs f.moreCalls initial pair.active rfl
  exact ⟨final,b,events,run,result,count,read_cell hooks own,refs,keys⟩

theorem Corresponds.heap_post {ts js : List Nat} {f : File} (pair : Corresponds ts js f)
    (correct : ProgramCorrect ts js) (xs : Units) (legal : Valid xs)
    (start : JSNumber) (num : start.Valid) (s : Heap) (x : Ref) (hooks : Hooks)
    (initial : (s x).own indexKey = some (Cell.descriptor ⟨start,true⟩)) :
    ∃ final b events out,
      f.matcher.invokeMany hooks x xs f.moreCalls s = some ⟨final, .ok b, events⟩ ∧
      ordinaryGet hooks 1 x indexKey (.ref x) final = some ⟨final,.ok (.prim (.num out)),[]⟩ ∧
      f.post xs out = true ∧ events.length = f.moreCalls + 1 ∧
      (∀ y, y ≠ x → final y = s y) ∧
      (∀ k, k ≠ indexKey → (final x).own k = (s x).own k) := by
  obtain ⟨final,b,events,run,_,count,read,refs,keys⟩ := pair.heap xs start s x hooks initial
  exact ⟨final,b,events,_,run,read,pair.correct.mp correct xs legal start num,count,refs,keys⟩

end ECMA.RegExp.Index
