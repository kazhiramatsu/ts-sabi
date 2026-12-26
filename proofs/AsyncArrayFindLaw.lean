import AsyncArrayFindSearch

/- A complete set of distinguishing histories. The empty input fixes
   the fallback d. A singleton [x] detects every disagreement except at
   x = d. If one side accepts d and the other skips it, a later match
   y can expose that difference, and the pair [d,y] already does so.
   The argument is independent of the predicate language. -/
namespace ECMA.AsyncArrayFind

theorem output_cons (test : Int → Bool) (d x : Int) (xs : List Int) :
    output (x :: xs) test d = if test x then x else output xs test d := by
  cases h : test x <;> simp [output,h]

theorem only_fallback {p q : Int → Bool} {d : Int} (first : p d = true) (skip : q d = false)
    (two : ∀ y, output [d,y] p d = output [d,y] q d) (xs : List Int) : output xs q d = d := by
  unfold output
  cases matched : xs.find? q with
  | none => rfl
  | some y =>
    have eq := two y
    simp [output,first,skip,List.find?_some matched] at eq
    exact eq.symm

theorem complete_histories {p q : Int → Bool} {d e : Int} (empty : d = e)
    (one : ∀ x, output [x] p d = output [x] q e)
    (two : ∀ y, output [d,y] p d = output [d,y] q e) (xs : List Int) :
    output xs p d = output xs q e := by
  subst e
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [output_cons,output_cons]
    have hx := one x
    cases l : p x <;> cases r : q x
    · exact ih
    · have same : d = x := by simpa [output,l,r] using hx
      subst x
      exact only_fallback r l (fun y => (two y).symm) xs
    · have same : x = d := by simpa [output,l,r] using hx
      subst x
      exact (only_fallback l r two xs).symm
    · rfl

theorem File.complete (f : File) (c : Int)
    (empty : f.returned [] c = f.wanted [] c)
    (one : ∀ x, f.returned [x] c = f.wanted [x] c)
    (two : ∀ x, f.returned [f.initial c,x] c = f.wanted [f.initial c,x] c)
    (xs : List Int) : f.judge xs c = true :=
  beq_iff_eq.mpr (complete_histories (p := f.test c)
    (q := f.spec.test f.postCapture c) (d := f.initial c) (e := f.spec.seed f.postCapture c)
    empty one two xs)

theorem File.small_iff (f : File) :
    (∀ xs : List Int, xs.length < NativeArray.limit → ∀ c, f.judge xs c = true) ↔
    ∀ xs : List Int, xs.length ≤ 2 → ∀ c, f.judge xs c = true := by
  constructor
  · exact fun all xs short => all xs (Nat.lt_of_le_of_lt short (by decide))
  · intro short xs _ c
    exact f.complete c (beq_iff_eq.mp (short [] (by decide) c))
      (fun x => beq_iff_eq.mp (short [x] (by simp) c))
      (fun x => beq_iff_eq.mp (short [f.initial c,x] (by simp) c)) xs

end ECMA.AsyncArrayFind
