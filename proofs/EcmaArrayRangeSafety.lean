import EcmaArrayRanges

namespace ECMA.Arrays.Sparse.RangeOps
open Primitive Splice

-- These facts also hold when a write or delete fails after earlier
-- updates. Neither read-only length nor non-extensibility is excluded.
structure Safe (s : State) (out : Completion) : Prop where
  valid : Valid out.state
  length : out.state.length = s.length

variable {s : State} {src dst i n : Nat} {r : Interval}

theorem safe_done (ok : Valid s) : Safe s (done s) := ⟨ok,rfl⟩

theorem Safe.bind {out : Completion} {f : State → Completion} (first : Safe s out)
    (next : ∀ u, Valid u → u.length = s.length → Safe u (f u)) :
    Safe s (out.bind f) := by
  rw [Completion.bind]
  split
  · exact first
  · have h := next out.state first.valid first.length
    exact ⟨h.valid,h.length.trans first.length⟩

theorem safe_write (ok : Valid s) (inside : i < s.length) (v : Value) :
    Safe s (s.write (.nat i) v) := by
  refine ⟨ok.write ..,?_⟩
  rcases write_result s (.nat i) v with fail | ⟨_,len,_⟩
  · rw [fail]; rfl
  · rw [len, Nat.max_eq_left]
    rw [Key.bound]
    split <;> omega

theorem safe_erase (ok : Valid s) (i : Nat) : Safe s (s.erase (.nat i)) := by
  refine ⟨ok.erase _,?_⟩
  rcases erase_result s (.nat i) with fail | ⟨_,len,_⟩
  · rw [fail]; rfl
  · exact len

theorem safe_move (ok : Valid s) (src : Nat) (inside : dst < s.length) :
    Safe s (move s src dst) := by
  rw [move]
  split
  · exact safe_write ok inside _
  · exact safe_erase ok _

theorem safe_left (ok : Valid s) (src : Nat) (fit : dst+n ≤ s.length) :
    Safe s (left s src dst n) := by
  induction n generalizing s src dst with
  | zero => exact safe_done ok
  | succ n ih =>
    rw [left]
    apply (safe_move ok src (by omega : dst < s.length)).bind
    exact fun _ h len => ih h _ (by omega)

theorem safe_right (ok : Valid s) (src : Nat) (fit : dst+n ≤ s.length) :
    Safe s (right s src dst n) := by
  induction n generalizing s with
  | zero => exact safe_done ok
  | succ n ih =>
    rw [right]
    apply (safe_move ok (src+n) (by omega : dst+n < s.length)).bind
    exact fun _ h len => ih h (by omega)

theorem safe_copy (ok : Valid s) (fit : r.fits s.length) : Safe s (runCopy s r) := by
  rw [runCopy]
  split
  · exact safe_right ok _ fit.2
  · exact safe_left ok _ fit.2

theorem safe_run (ok : Valid s) (v : Value) (fit : i+n ≤ s.length) :
    Safe s (writeRun s v i n) := by
  induction n generalizing i s with
  | zero => exact safe_done ok
  | succ n ih =>
    rw [writeRun]
    apply (safe_write ok (by omega : i < s.length) v).bind
    exact fun _ h len => ih h (by omega)

theorem safe_slot (ok : Valid s) (inside : i < s.length) (value : Option Value) :
    Safe s (putSlot s i value) := by
  cases value
  · exact safe_erase ok _
  · exact safe_write ok inside _

theorem safe_swap (ok : Valid s) (low : src < s.length) (high : dst < s.length) :
    Safe s (swap s src dst) := by
  simp only [swap]
  split
  · exact safe_done ok
  · apply (safe_slot ok low _).bind
    exact fun _ h len => safe_slot h (len ▸ high) _

theorem safe_swaps (ok : Valid s) (fit : src + 2*n ≤ dst) (endAt : dst ≤ s.length) :
    Safe s (swaps s src dst n) := by
  induction n generalizing src dst s with
  | zero => exact safe_done ok
  | succ n ih =>
    rw [swaps]
    apply (safe_swap ok (by omega : src < s.length) (by omega : dst-1 < s.length)).bind
    exact fun _ h len => ih h (by omega) (by omega)

theorem Method.safe (m : Method) (ok : Valid s) : Safe s (m.run s) := by
  cases m with
  | reverse => exact safe_swaps ok (by omega) (Nat.le_refl _)
  | toReversed => exact ⟨(fresh_ordinary ok.length _).toValid,rfl⟩
  | copyWithin => exact safe_copy ok (interval_fits ..)
  | fill => exact safe_run ok _ (count_bound ..)

end ECMA.Arrays.Sparse.RangeOps
