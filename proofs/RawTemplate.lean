import SourceTokens

/- ECMA-262 §§12.9.6 and 22.1.2.4. Raw template segments preserve
   backslashes and line continuations. Both CR and CRLF stand for LF.
   Encode the normalized text in the ordinary quoted-token alphabet
   without ever turning escape-like text into an actual escape. -/
namespace Source.RawTemplate

def normalize : List Nat → List Nat
  | [] => []
  | 13 :: 10 :: xs => 10 :: normalize xs
  | 13 :: xs => 10 :: normalize xs
  | n :: xs => n :: normalize xs

def quote : List Nat → List Nat
  | [] => []
  | n :: xs =>
    if n == 92 then 92 :: 92 :: quote xs
    else if n == 10 then 92 :: 110 :: quote xs
    else if n == 13 then 92 :: 114 :: quote xs
    else n :: quote xs

private theorem unescape_quote (input acc : List Nat) (legal : ∀ n ∈ input, n ≤ 0x10ffff) :
    unescape .plain acc (quote input) = some (acc.reverse ++ input) := by
  induction input generalizing acc with
  | nil => simp [quote,unescape]
  | cons n xs ih =>
    have ok := legal n (by simp)
    have step := ih (n :: acc) (fun k h => legal k (by simp [h]))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at step
    rw [quote]
    by_cases slash : n = 92
    · subst n
      exact step
    by_cases lf : n = 10
    · subst n
      exact step
    by_cases cr : n = 13
    · subst n
      exact step
    simp only [beq_iff_eq, slash,lf,cr,ite_false]
    rw [unescape] <;> simp [slash,lf,cr,ok,step]

theorem normalize_legal (input : List Nat) (legal : ∀ n ∈ input, n ≤ 0x10ffff) :
    ∀ n ∈ normalize input, n ≤ 0x10ffff := by
  induction input using normalize.induct <;> simp_all [normalize] <;> grind

theorem decoded (input : List Nat) (legal : ∀ n ∈ input, n ≤ 0x10ffff) :
    decode (quote (normalize input)) = some ((normalize input).flatMap codeUnits) := by
  simp [decode,unescape_quote _ [] (normalize_legal input legal)]

-- A backslash and its successor are one lexical unit. In particular,
-- escaped dollar-brace and backtick characters stay in the raw segment.
def segment (acc : List Nat) : List Nat → Option (Token × Bool × List Nat)
  | [] | [92] => none
  | 96 :: rest => some (.quoted (quote (normalize acc.reverse)), false, rest)
  | 36 :: 123 :: rest => some (.quoted (quote (normalize acc.reverse)), true, rest)
  | 92 :: n :: rest => segment (n :: 92 :: acc) rest
  | n :: rest => segment (n :: acc) rest

end Source.RawTemplate
