import Signed

/- Evaluate the digits of a numeric token before any floating-point rounding.
   Syntax (including numeric separator placement) is checked by the parser.
   The verifier passes the ASCII codes, including separators, to the kernel. -/
namespace Numeral
open Rounding

def digit (c : Nat) : Nat :=
  if 48 ≤ c ∧ c ≤ 57 then c - 48
  else if 65 ≤ c ∧ c ≤ 70 then c - 55
  else if 97 ≤ c ∧ c ≤ 102 then c - 87
  else 16

def scan (base acc : Nat) : List Nat → Option Nat
  | [] => some acc
  | c :: cs => if digit c < base then scan base (acc * base + digit c) cs else none

def positional (base : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => digit c * base ^ cs.length + positional base cs

theorem scan_iff (base acc : Nat) (cs : List Nat) (n : Nat) :
    scan base acc cs = some n ↔
    (∀ c ∈ cs, digit c < base) ∧ n = acc * base ^ cs.length + positional base cs := by
  induction cs generalizing acc with
  | nil => simp [scan, positional, eq_comm]
  | cons c cs ih =>
    by_cases h : digit c < base
    · simp only [scan, h, ↓reduceIte, ih, List.forall_mem_cons, true_and,
        positional, List.length_cons, Nat.pow_succ', Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    · simp [scan, h]

structure Exact where
  coefficient : Nat
  exponent : Int
  deriving Repr

def Exact.numerator (x : Exact) := x.coefficient * 10 ^ x.exponent.toNat * JSNum.scale
def Exact.denominator (x : Exact) := 10 ^ (-x.exponent).toNat

theorem Exact.positive (x : Exact) : 0 < x.denominator :=
  Nat.pow_pos (by decide : 0 < 10)

def digits (base : Nat) (cs : List Nat) : Option Nat :=
  if cs.isEmpty then none else scan base 0 cs

def exponent : List Nat → Option Int
  | 45 :: cs => (digits 10 cs).map (fun n => -(n : Int))
  | 43 :: cs => (digits 10 cs).map Int.ofNat
  | cs => (digits 10 cs).map Int.ofNat

def decimal (cs : List Nat) : Option Exact := do
  let (mantissa, power) ← match cs.splitOnP (fun c => c == 101 || c == 69) with
    | [m] => some (m, (0 : Int))
    | [m, e] => (exponent e).map (m, ·)
    | _ => none
  let (whole, fraction) ← match mantissa.splitOn 46 with
    | [w] => some (w, [])
    | [w, f] => some (w, f)
    | _ => none
  let n ← digits 10 (whole ++ fraction)
  return ⟨n, power - fraction.length⟩

def integer (base : Nat) (cs : List Nat) : Option Exact :=
  (digits base cs).map fun n => ⟨n, 0⟩

def parse (token : List Nat) : Option Exact :=
  match token.filter (· != 95) with
  | 48 :: 120 :: cs | 48 :: 88 :: cs => integer 16 cs
  | 48 :: 111 :: cs | 48 :: 79 :: cs => integer 8 cs
  | 48 :: 98 :: cs | 48 :: 66 :: cs => integer 2 cs
  | cs => decimal cs

-- A short token can have an arbitrarily large decimal exponent. Bound
-- the actual powers evaluated in the kernel, with a proof for each limit.
theorem overflow {n d : Nat} (hd : 0 < d) (h : units infinity * d ≤ n) :
    round n d = infinity := by
  have lo := round_mono hd h
  rw [round_exact (Nat.le_refl _) hd] at lo
  exact Nat.le_antisymm (nearest n d hd).1 lo

theorem underflow {n d : Nat} (hd : 0 < d) (h : 2 * n ≤ d) : round n d = 0 := by
  apply (round_iff hd).mpr
  refine ⟨Nat.zero_le _, ?_⟩
  intro m _
  refine ⟨?_, fun _ => Or.inr rfl⟩
  cases m with
  | zero => exact Nat.le_refl _
  | succ k =>
    have h₁ : 1 ≤ units (k+1) := units_mono (show 1 ≤ k+1 by omega)
    have h₂ : d ≤ units (k+1) * d := by simpa using Nat.mul_le_mul_right d h₁
    simp only [distance, units_zero, Nat.zero_mul]
    omega

def Exact.code (x : Exact) : Nat :=
  if x.coefficient = 0 then 0
  else if 309 ≤ x.exponent.toNat then infinity
  else if x.coefficient.log2 + 1076 ≤ (-x.exponent).toNat then 0
  else round x.numerator x.denominator

set_option exponentiation.threshold 4096 in
theorem Exact.code_eq (x : Exact) : x.code = round x.numerator x.denominator := by
  unfold code
  split
  next h => simp [numerator, h, round_zero x.positive]
  next hn =>
    split
    next h =>
      symm
      apply overflow x.positive
      have hz : (-x.exponent).toNat = 0 := by omega
      rw [denominator, hz, Nat.pow_zero, Nat.mul_one, numerator]
      have hb : units infinity ≤ 10 ^ 309 * JSNum.scale := by decide +kernel
      apply Nat.le_trans hb
      apply Nat.mul_le_mul_right
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 10) h)
        (Nat.le_mul_of_pos_left _ (by omega))
    next =>
      split
      next h =>
        symm
        apply underflow x.positive
        have hz : x.exponent.toNat = 0 := by omega
        rw [numerator, hz, Nat.pow_zero, Nat.mul_one, denominator]
        calc
          _ ≤ 2 * (2 ^ (x.coefficient.log2+1) * JSNum.scale) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_log2_self))
          _ = 2 ^ (x.coefficient.log2 + 1076) := by
            rw [JSNum.scale, ← Nat.pow_add, ← Nat.pow_succ']
          _ ≤ 2 ^ (-x.exponent).toNat := Nat.pow_le_pow_right (by decide) h
          _ ≤ _ := Nat.pow_le_pow_left (by decide) _
      next => rfl

def read (token : List Nat) : Option Nat := (parse token).map Exact.code

theorem read_iff (token : List Nat) (code : Nat) :
    read token = some code ↔
      ∃ x, parse token = some x ∧ Nearest x.numerator x.denominator code := by
  simp only [read, Option.map_eq_some_iff, Exact.code_eq]
  exact exists_congr fun x => and_congr_right fun _ => round_iff x.positive

@[simp] def literal (token : List Nat) (code : Nat) (_ : read token = some code) :
    JSNumber := .ord code

theorem valid (token : List Nat) (code : Nat) (h : read token = some code) :
    (literal token code h).Valid := by
  obtain ⟨_, _, hn⟩ := (read_iff _ _).mp h
  exact hn.1

set_option exponentiation.threshold 4096 in
theorem exact_integer (n code : Nat) (h : JSNum.Represents n code) :
    round (Exact.numerator ⟨n, 0⟩) (Exact.denominator ⟨n, 0⟩) = code := by
  have hr := round_exact (Nat.le_of_lt h.1) (by decide : 0 < 1)
  simpa [Exact.numerator, Exact.denominator, JSNum.scale, h.2] using hr

end Numeral
