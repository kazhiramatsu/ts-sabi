import RegExpSurrogate

namespace ECMA.RegExp.Case
open JSText

/- Canonicalize and WordCharacters, ECMA-262 (2025), §§22.2.2.7.3 and
   22.2.2.9.3. ASCII case pairs are closed in the pattern. In Unicode
   ignore-case mode exactly two other characters fold to ASCII according
   to the C/S mappings in Unicode 16.0 CaseFolding.txt. Represent them by
   those ASCII letters before matching, including for word boundaries.
   All other input code units retain their identity. The reader rejects
   patterns whose comparison requires unsupported Unicode case mappings.
   Neither mapping can change a UTF-16 boundary or a returned index. -/

def point (n : Nat) : Nat :=
  if n = 0x17f then 115 else if n = 0x212a then 107 else n

def unit (enabled : Bool) (u : UInt16) : UInt16 :=
  if enabled then (point u.toNat).toUInt16 else u

def input (enabled : Bool) (xs : Units) : Units :=
  if enabled then xs.map (unit true) else xs

theorem unit_true (u : UInt16) : (unit true u).toNat = point u.toNat := by
  have lt : point u.toNat < 65536 := by
    have h := u.toNat_lt
    unfold point
    split <;> (try split) <;> omega
  simp only [unit,ite_true,Nat.toUInt16_eq,UInt16.toNat_ofNat',Nat.mod_eq_of_lt lt]

theorem word (n : Nat) :
    Class.word.accepts (point n) =
      (Class.word.accepts n || n == 0x17f || n == 0x212a) := by
  unfold point
  split
  · rename_i h
    subst n
    decide
  split
  · rename_i h
    subst n
    decide
  · rename_i no yes
    simp [beq_eq_false_iff_ne.mpr no,beq_eq_false_iff_ne.mpr yes]

theorem length_input (enabled : Bool) (xs : Units) :
    (input enabled xs).length = xs.length := by cases enabled <;> simp [input]

theorem input_cons (enabled : Bool) (u : UInt16) (xs : Units) :
    input enabled (u :: xs) = unit enabled u :: input enabled xs := by cases enabled <;> rfl

def cuts (enabled : Bool) (ks : List Nat) : List Nat :=
  if enabled then 0x17f :: 0x180 :: 0x212a :: 0x212b :: ks else ks

theorem unit_congr {u v : UInt16} {ks : List Nat} {enabled : Bool}
    (agree : SameCell u.toNat v.toNat (cuts enabled ks)) :
    SameCell (unit enabled u).toNat (unit enabled v).toNat ks := by
  cases enabled with
  | false => exact agree
  | true =>
      rw [unit_true,unit_true]
      simp only [cuts,ite_true] at agree
      have s := agree 0x17f (by simp)
      have s' := agree 0x180 (by simp)
      have k := agree 0x212a (by simp)
      have k' := agree 0x212b (by simp)
      intro n mem
      have h := agree n (by simp [mem])
      unfold point
      split <;> split <;> (try split) <;> (try split) <;> omega

theorem high (n : Nat) : highSurrogate (point n) = highSurrogate n := by
  unfold point
  split
  · rename_i h; subst n; rfl
  split
  · rename_i h; subst n; rfl
  · rfl

theorem low (n : Nat) : lowSurrogate (point n) = lowSurrogate n := by
  unfold point
  split
  · rename_i h; subst n; rfl
  split
  · rename_i h; subst n; rfl
  · rfl

theorem unchanged {n : Nat} (nonascii : 0xd800 ≤ n) : point n = n := by
  unfold point
  split <;> (try split) <;> omega

theorem decode_input (unicode : Bool) (xs : Units) :
    decode unicode (input true xs) = (decode unicode xs).map point := by
  match xs with
  | [] => rfl
  | [u] => simp [input,decode,unit_true]
  | u :: v :: tail =>
      rw [input_cons,input_cons,decode,decode.eq_3 unicode u v tail]
      simp only [unit_true,high,low]
      split
      · rename_i paired
        obtain ⟨h,l⟩ := (Bool.and_eq_true ..).mp paired
        have hi := ((Bool.and_eq_true ..).mp h).2
        have wide := (combine_covers _ _ hi l).1
        simp only [highSurrogate,lowSurrogate,decide_eq_true_eq] at hi l
        rw [List.map_cons,unchanged hi.1,unchanged (n := v.toNat) (by omega),
          unchanged (n := combine u.toNat v.toNat) (by omega),decode_input unicode tail]
      · have ih := decode_input unicode (v :: tail)
        rw [input_cons] at ih
        rw [ih,List.map_cons]
termination_by structural xs

end ECMA.RegExp.Case
