import Coverage

/- A second pass over the original Unicode scalar values. This lexer is for
   the closed verifier fragment. TypeScript syntax checking still belongs
   to the compiler. Whitespace follows tsc-syntax, including U+0085, U+200B
   and the byte order mark. Quotes and comments hide punctuation. -/
namespace Source

inductive Token where
  | word (text : List Nat)
  | quoted (content : List Nat)
  | punct (code : Nat)
  | gap
  deriving DecidableEq, Inhabited

def letters (s : String) := s.toList.map Char.toNat

def lineEnd (n : Nat) : Bool := n == 10 || n == 13 || n == 0x2028 || n == 0x2029

def space (n : Nat) : Bool :=
  if n < 128 then n == 32 || (9 ≤ n && n ≤ 13)
  else n == 0x85 || n == 0xa0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200b) ||
    n == 0x2028 || n == 0x2029 || n == 0x202f || n == 0x205f || n == 0x3000 || n == 0xfeff

-- The parser checks the legality of identifier characters separately.
def wordUnit (n : Nat) : Bool :=
  (97 ≤ n && n ≤ 122) || (65 ≤ n && n ≤ 90) || (48 ≤ n && n ≤ 57) ||
  n == 95 || n == 36 || 128 ≤ n

def hexDigit (n : Nat) : Option Nat :=
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

def decimalDigit (n : Nat) : Bool := 48 ≤ n && n ≤ 57

def numberHead (w : List Nat) : Bool :=
  w.head?.any fun c => decimalDigit c || c == 46

-- The pending word is reversed. A sign belongs to an exponent only
-- after a decimal mantissa, so 0xFE-1 and fee+1 remain subtractions
-- and additions. Whitespace or comments terminate the word as usual.
def numericPunctuation (word : List Nat) (c : Nat) (next : List Nat) : Bool :=
  if c == 46 then
    if word.isEmpty then next.head?.any decimalDigit
    else word.getLast?.any decimalDigit && word.all (fun d => decimalDigit d || d == 95)
  else if c == 43 || c == 45 then
    match word with
    | 69 :: rest | 101 :: rest =>
      rest.getLast?.any (fun d => decimalDigit d || d == 46) &&
      rest.all (fun d => decimalDigit d || d == 95 || d == 46)
    | _ => false
  else false

inductive Mode where
  | code
  | slash
  | line
  | block (star : Bool)
  | string (quote : Nat) (escaped : Bool)
  | escape
  | unicode
  | hex (left : Nat) (value : Nat)
  | extended (digits : Bool) (value : Nat)

-- The current word and accumulated tokens are both stored in reverse.
def flush (word : List Nat) (out : List Token) : List Token :=
  if word.isEmpty then out else .word word.reverse :: out

-- A line terminator after return ends the statement, even inside a
-- multiline comment. Trivia must also prevent the next punctuation
-- character from completing an operator such as !== or =>.
def separate (line : Bool) (out : List Token) : List Token :=
  match out with
  | .word w :: _ => if line && w == letters "return" then .gap :: out else out
  | .punct 33 :: _ | .punct 38 :: _ | .punct 43 :: _ | .punct 45 :: _
  | .punct 42 :: _ | .punct 60 :: _ | .punct 62 :: _
  | .punct 61 :: _ | .punct 124 :: _ => .gap :: out
  | _ => out

def scan (mode : Mode) (word : List Nat) (out : List Token) :
    List Nat → Option (List Token)
  | [] =>
    match mode with
    | .code | .line => some (flush word out).reverse
    | .slash => some (.punct 47 :: out).reverse
    | _ => none
  | n :: ns =>
    match mode with
    | .line => if lineEnd n then scan .code [] (separate true out) ns else scan .line [] out ns
    | .block star =>
      if star && n == 47 then scan .code [] out ns
      else scan (.block (n == 42)) [] (if lineEnd n then separate true out else out) ns
    | .string q escaped =>
      if !escaped && n == q then scan .code [] (.quoted word.reverse :: out) ns
      else scan (.string q (!escaped && n == 92)) (n :: word) out ns
    | .escape => if n == 117 then scan .unicode word out ns else none
    | .unicode =>
      if n == 123 then scan (.extended false 0) word out ns
      else (hexDigit n).bind (fun d => scan (.hex 3 d) word out ns)
    | .hex left value =>
      (hexDigit n).bind fun d =>
        let v := 16 * value + d
        if left == 1 then scan .code (v :: word) out ns
        else scan (.hex (left - 1) v) word out ns
    | .extended digits value =>
      if digits && n == 125 then scan .code (value :: word) out ns
      else (hexDigit n).bind (fun d => scan (.extended true (16 * value + d)) word out ns)
    | .code | .slash =>
      let slash := match mode with | .slash => true | _ => false
      if slash && n == 47 then scan .line [] out ns
      else if slash && n == 42 then scan (.block false) [] (separate false out) ns
      else
        let prev := if slash then Token.punct 47 :: out else out
        if space n then scan .code [] (separate (lineEnd n) (flush word prev)) ns
        else if wordUnit n || numericPunctuation word n ns then scan .code (n :: word) prev ns
        else if n == 92 then scan .escape word prev ns
        else
          let done := flush word prev
          if n == 47 then scan .slash [] done ns
          else if n == 34 || n == 39 then scan (.string n false) [] done ns
          else if n == 96 then none
          else scan .code [] (.punct n :: done) ns

def lex : List Nat → Option (List Token)
  | 35 :: 33 :: rest => scan .line [] [] rest
  | text => scan .code [] [] text

structure Header where
  binding : Coverage.Binding
  name : List Nat
  predicate : Bool
  parameters : List (List Nat)
  deriving DecidableEq

def header (d : Coverage.Decl) : Header := ⟨d.binding, d.name, d.predicate, d.parameters⟩

def keyword (name : List Nat) : Option Coverage.Binding :=
  if name == [102,117,110,99,116,105,111,110] then some .function
  else if name == [99,111,110,115,116] then some .arrow
  else none

theorem mapM_at {α β : Type} (decode : α → Option β) {rs : List α} {values : List β}
    (h : rs.mapM decode = some values) :
    ∀ (i : Nat) value, values[i]? = some value ↔ ∃ raw, rs[i]? = some raw ∧ decode raw = some value := by
  induction rs generalizing values with
  | nil =>
    simp at h
    simp [h]
  | cons s rs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs, hvs, h⟩ := Option.bind_eq_some_iff.mp h
    change some (v :: vs) = some values at h
    cases h
    intro i value
    cases i <;> simp [hv, ih hvs]

end Source
