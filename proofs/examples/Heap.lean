import HeapCertificate

/- Two balance writes can name one location. Preserve the intermediate
   write in the trace even though the final balance may be unchanged. -/
namespace Example.HeapTransfer
open ECMA.Objects ECMA.Objects.Balance
open ECMA.Effect.Heap (Change)

variable {s t u : Heap} {l r : Ref} {x y a b : Int}

theorem steps : heapFile.code = [.subLeft, .addRight] := by rfl'

theorem trace (hooks : Hooks) (n : Int)
    (left : change hooks l r n .subLeft s = some ⟨t, .ok (), [.define l key (.big a)]⟩)
    (right : change hooks l r n .addRight t = some ⟨u, .ok (), [.define r key (.big b)]⟩) :
    run hooks l r n heapFile.code s =
      some ⟨u, .ok .undef, [.define l key (.big a), .define r key (.big b)]⟩ := by
  rw [steps, run]
  refine bind_ok (ys := [.define r key (.big b)]) left ?_
  rw [run]
  exact bind_ok (ys := []) right rfl

theorem same (hooks : Hooks) (n : Int) (initial : Has s l x) :
    ∃ final, run hooks l l n heapFile.code s =
      some ⟨final, .ok .undef, [.define l key (.big (x - n)), .define l key (.big x)]⟩ ∧
      Has final l x ∧ Frame l l s final := by
  obtain ⟨mid, first, sub, _, earlier⟩ :=
    change_own (l := l) (r := l) hooks n .subLeft rfl initial
  obtain ⟨final, last, add, _, later⟩ :=
    change_own (l := l) (r := l) hooks n .addRight rfl sub
  simp only [Change.update, Int.sub_add_cancel] at last add
  exact ⟨final, trace hooks n first last, add, earlier.trans later⟩

theorem separate (hooks : Hooks) (n : Int) (distinct : l ≠ r)
    (left : Has s l x) (right : Has s r y) :
    ∃ final, run hooks l r n heapFile.code s =
      some ⟨final, .ok .undef, [.define l key (.big (x - n)), .define r key (.big (y + n))]⟩ ∧
      Has final l (x - n) ∧ Has final r (y + n) ∧ Frame l r s final := by
  obtain ⟨mid, first, sub, kept, earlier⟩ :=
    change_own (l := l) (r := r) (i := l) hooks n .subLeft rfl left
  have still : Has mid r y := by simpa only [Has, kept r distinct.symm] using right
  obtain ⟨final, last, add, preserved, later⟩ :=
    change_own (l := l) (r := r) (i := r) hooks n .addRight rfl still
  have unchanged : Has final l (x - n) := by
    simpa only [Has, preserved l distinct, Change.update] using sub
  exact ⟨final, trace hooks n first last, unchanged, add, earlier.trans later⟩

-- Use the generated contract in addition to the concrete trace.
theorem preserved (hooks : Hooks) (n : Int) (left : Has s l x) (right : Has s r y) :
    ∃ final events after,
      run hooks l r n heapFile.code s = some ⟨final, .ok .undef, events⟩ ∧
      heapFile.test (l == r) n x y after = some (.ok (.bool true)) ∧
      (∀ i, (final i).proto = (s i).proto ∧ (final i).privates = (s i).privates) ∧
      (∀ i, i ≠ l → i ≠ r → final i = s i) := by
  obtain ⟨final, events, after, ran, _, accepted, frame, _⟩ := heap_properties hooks n left right
  exact ⟨final, events, after, ran, accepted,
    fun i => ⟨(frame.2 i).1, (frame.2 i).2.1⟩, frame.1⟩

end Example.HeapTransfer
