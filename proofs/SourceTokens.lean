import Source

namespace Source

/- Group balanced delimiters before parsing any expression. Punctuation
   sequences are significant only in code, never inside a quoted token. -/
inductive Item where
  | word (name : List Nat)
  | quoted (raw : List Nat)
  | punct (code : Nat)
  | group (opening : Nat) (inner : List Item)
  | equal (strict positive : Bool)
  | andOp
  | orOp
  | arrow
  | increment
  | decrement

def Item.atCode (n : Nat) : Item → Bool
  | .punct c => n == c
  | _ => false

def Item.named (s : String) : Item → Bool
  | .word w => letters s == w
  | _ => false

def close (opening : Nat) := if opening == 40 then 41 else opening + 2

def group (stack : List (Nat × List Item)) (acc : List Item) :
    List Token → Option (List Item)
  | [] => if stack.isEmpty then some acc.reverse else none
  | .gap :: ts =>
    -- Never join separated punctuation into an exponent or shift.
    let separated := match acc, ts with
      | .punct 42 :: _, .punct 42 :: _ | .punct 60 :: _, .punct 60 :: _
      | .punct 62 :: _, .punct 62 :: _ => true
      | _, _ => false
    if separated then none else
    -- The only word followed by a gap is a line-terminated return.
    -- Preserve a property named return on either side of a line break.
    let endOfReturn := match acc, ts with
      | .word _ :: .punct 46 :: _, _ | _, .punct 58 :: _ => false
      | .word w :: _, _ => w == letters "return"
      | _, _ => false
    group stack (if endOfReturn then .punct 59 :: acc else acc) ts
  | .word w :: ts => group stack (.word w :: acc) ts
  | .quoted q :: ts => group stack (.quoted q :: acc) ts
  -- Contiguous -- mutates the operand. Only separated minus signs
  -- can express a subtraction followed by negation or two negations.
  | .punct 45 :: .punct 45 :: ts => group stack (.decrement :: acc) ts
  -- Only adjacent plus signs mutate a counter. "+ +i" leaves it unchanged.
  | .punct 43 :: .punct 43 :: ts => group stack (.increment :: acc) ts
  | .punct 61 :: .punct 61 :: .punct 61 :: ts => group stack (.equal true true :: acc) ts
  | .punct 33 :: .punct 61 :: .punct 61 :: ts => group stack (.equal true false :: acc) ts
  | .punct 61 :: .punct 61 :: ts => group stack (.equal false true :: acc) ts
  | .punct 33 :: .punct 61 :: ts => group stack (.equal false false :: acc) ts
  | .punct 61 :: .punct 62 :: ts => group stack (.arrow :: acc) ts
  | .punct 38 :: .punct 38 :: ts => group stack (.andOp :: acc) ts
  | .punct 124 :: .punct 124 :: ts => group stack (.orOp :: acc) ts
  | .punct c :: ts =>
    if c == 40 || c == 91 || c == 123 then group ((c, acc) :: stack) [] ts
    else if c == 41 || c == 93 || c == 125 then
      match stack with
      | [] => none
      | (opening, before) :: more =>
        if close opening == c then group more (.group opening acc.reverse :: before) ts else none
    else group stack (.punct c :: acc) ts

end Source

/- Decode the contents of ordinary JavaScript string tokens. Escape
   sequences can name lone UTF-16 surrogates as well as full code points.
   Strict mode rules out octal and legacy decimal escapes. -/
namespace Source

inductive Escape where
  | plain
  | slash
  | unicode
  | fixed (left value : Nat)
  | braced (digits : Bool) (value : Nat)

def singleEscape (n : Nat) : Option Nat :=
  if n == 48 then some 0
  else if 49 ≤ n && n ≤ 57 then none
  else if n == 98 then some 8
  else if n == 102 then some 12
  else if n == 110 then some 10
  else if n == 114 then some 13
  else if n == 116 then some 9
  else if n == 118 then some 11
  else some n

def unescape (state : Escape) (acc : List Nat) : List Nat → Option (List Nat)
  | [] =>
    match state with
    | .plain => some acc.reverse
    | _ => none
  | 13 :: 10 :: rest =>
    match state with
    | .slash => unescape .plain acc rest
    | _ => none
  | n :: ns =>
    match state with
    | .plain =>
      if n == 92 then unescape .slash acc ns
      else if n == 10 || n == 13 || n > 0x10ffff then none
      else unescape .plain (n :: acc) ns
    | .slash =>
      if lineEnd n then unescape .plain acc ns
      else if n == 117 then unescape .unicode acc ns
      else if n == 120 then unescape (.fixed 2 0) acc ns
      else if n == 48 && ns.head?.any (fun d => 48 ≤ d && d ≤ 57) then none
      else (singleEscape n).bind fun d => unescape .plain (d :: acc) ns
    | .unicode =>
      if n == 123 then unescape (.braced false 0) acc ns
      else (hexDigit n).bind fun d => unescape (.fixed 3 d) acc ns
    | .fixed left value =>
      (hexDigit n).bind fun d =>
        let v := value * 16 + d
        if left == 1 then unescape .plain (v :: acc) ns
        else unescape (.fixed (left - 1) v) acc ns
    | .braced digits value =>
      if digits && n == 125 then unescape .plain (value :: acc) ns
      else (hexDigit n).bind fun d =>
        let v := value * 16 + d
        if v ≤ 0x10ffff then unescape (.braced true v) acc ns else none

def codeUnits (n : Nat) : List UInt16 :=
  if n < 0x10000 then [UInt16.ofNat n] else
    [UInt16.ofNat (0xd800 + (n - 0x10000) / 1024),
     UInt16.ofNat (0xdc00 + (n - 0x10000) % 1024)]

def decode (raw : List Nat) : Option (List UInt16) :=
  (unescape .plain [] raw).map (List.flatMap codeUnits)

theorem single_unit (n : Nat) (h : n < 0x10000) : (codeUnits n).map UInt16.toNat = [n] := by
  simp [codeUnits, h, Nat.mod_eq_of_lt h]

theorem surrogate_pair (n : Nat) (lo : 0x10000 ≤ n) (hi : n ≤ 0x10ffff) :
    ∃ a b, (codeUnits n).map UInt16.toNat = [a, b] ∧
      0xd800 ≤ a ∧ a < 0xdc00 ∧ 0xdc00 ≤ b ∧ b < 0xe000 ∧
      0x10000 + (a - 0xd800) * 1024 + (b - 0xdc00) = n := by
  let a := 0xd800 + (n - 0x10000) / 1024
  let b := 0xdc00 + (n - 0x10000) % 1024
  have ha : a < 65536 := by unfold a; omega
  have hb : b < 65536 := by unfold b; omega
  refine ⟨a, b, ?_, ?_⟩
  · simp only [codeUnits, Nat.not_lt.mpr lo, ite_false, List.map_cons, List.map_nil]
    change [(UInt16.ofNat a).toNat, (UInt16.ofNat b).toNat] = [a, b]
    simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · unfold a b
    omega

theorem codeUnits_width (n : Nat) :
    (codeUnits n).length = if n < 0x10000 then 1 else 2 := by
  unfold codeUnits
  split <;> rfl

end Source
