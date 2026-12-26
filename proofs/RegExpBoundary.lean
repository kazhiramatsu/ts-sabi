import RegExpStream

namespace ECMA.RegExp
open JSText

/- Characterize ECMAScript assertions directly by the two characters
   around a split point. The outside of either edge is never a word.
   Word membership is ASCII unless Unicode case folding is enabled,
   a mode outside this reader. -/
theorem preceding_word (m : Bool) (xs : Codes) :
    (cursor m outside xs).word = xs.getLast?.any Class.word.accepts := by
  cases h : xs.getLast? with
  | none =>
      rw [List.getLast?_eq_none_iff.mp h]
      rfl
  | some u =>
      obtain ⟨head,rfl⟩ := List.getLast?_eq_some_iff.mp h
      simp [cursor, mark]

theorem following_word (m : Bool) (xs : Codes) :
    (endHint m xs).word = xs.head?.any Class.word.accepts := by
  cases xs <;> rfl

theorem boundary_iff (m positive : Bool) (xs : Codes) :
    Hit m (.wordBoundary positive) xs ↔
      ∃ before after, xs = before ++ after ∧
        (before.getLast?.any Class.word.accepts != after.head?.any Class.word.accepts) =
          positive := by
  constructor
  · rintro ⟨before, tail, b, rest, rfl, h⟩
    cases h with
    | wordBoundary valid =>
        rw [boundary, preceding_word, following_word, beq_iff_eq] at valid
        exact ⟨before,tail,rfl,valid⟩
  · rintro ⟨before, after, rfl, h⟩
    refine ⟨before, after, _, _, rfl, Run.wordBoundary ?_⟩
    rw [boundary, preceding_word, following_word, beq_iff_eq]
    exact h

theorem has_boundary (m : Bool) (xs : Codes) :
    Hit m (.wordBoundary true) xs ↔ xs.any Class.word.accepts = true := by
  rw [boundary_iff, List.any_eq_true]
  constructor
  · rintro ⟨before, after, rfl, xor⟩
    by_cases left : before.getLast?.any Class.word.accepts = true
    · obtain ⟨u, mem, word⟩ := (Option.any_eq_true ..).mp left
      exact ⟨u, List.mem_append_left _ (List.mem_of_mem_getLast? mem), word⟩
    · rw [Bool.not_eq_true] at left
      rw [left] at xor
      have right : after.head?.any Class.word.accepts = true := by
        cases h : after.head?.any Class.word.accepts <;> simp_all
      obtain ⟨u, mem, word⟩ := (Option.any_eq_true ..).mp right
      exact ⟨u, List.mem_append_right _ (List.mem_of_mem_head? mem), word⟩
  · rintro ⟨u,mem,word⟩
    cases h : xs.find? Class.word.accepts with
    | none => exact False.elim ((List.find?_eq_none.mp h) u mem word)
    | some v =>
        obtain ⟨yes, before, after, rfl, earlier⟩ := List.find?_eq_some_iff_append.mp h
        have notWord : before.getLast?.any Class.word.accepts = false := by
          apply (Bool.not_eq_true _).mp
          intro last
          obtain ⟨x, found, yes⟩ := (Option.any_eq_true ..).mp last
          have no := earlier x (List.mem_of_mem_getLast? found)
          simp [yes] at no
        exact ⟨before, v :: after, rfl, by simp [notWord, yes]⟩

theorem word_boundary_test (m unicode : Bool) (xs : Units) :
    Pattern.testWith (.wordBoundary true) unicode m xs =
      (decode unicode xs).any Class.word.accepts := by
  rw [Bool.eq_iff_iff, Pattern.testWith_iff, has_boundary]


theorem non_ascii_not_word (c : Nat) (large : 128 ≤ c) : Class.word.accepts c = false := by
  simp [Class.word, Class.digit, Class.single, Class.accepts]
  omega

theorem decoded_word (unicode : Bool) (xs : Units) :
    (decode unicode xs).any Class.word.accepts =
      xs.any (fun u => Class.word.accepts u.toNat) := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | u :: v :: tail =>
      rw [decode]
      split
      · rename_i paired
        obtain ⟨a, low⟩ := (Bool.and_eq_true ..).mp paired
        have high := ((Bool.and_eq_true ..).mp a).2
        have pair := (combine_covers _ _ high low).1
        simp only [highSurrogate, lowSurrogate, decide_eq_true_iff] at high low
        rw [List.any_cons, non_ascii_not_word _ (by omega), decoded_word unicode tail,
          List.any_cons, List.any_cons, non_ascii_not_word _ (by omega),
          non_ascii_not_word _ (by omega)]
        rfl
      · rw [List.any_cons, decoded_word unicode (v :: tail)]
        rfl
termination_by structural xs

theorem boundary_flag_independent (u m v n : Bool) (xs : Units) :
    Pattern.testWith (.wordBoundary true) u m xs = Pattern.testWith (.wordBoundary true) v n xs := by
  rw [word_boundary_test, word_boundary_test, decoded_word, decoded_word]

end ECMA.RegExp
