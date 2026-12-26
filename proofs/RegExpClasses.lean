import RegExpSurrogate
import Source

namespace ECMA.RegExp
open JSText

/- CharacterClassEscapes and ClassRanges (ECMA-262 §22.2).
   The scanner passes one Nat per code point or UTF-16 unit to this parser. -/
def Class.space : Class :=
  [.range 9 13, .single 32, .single 0xa0, .single 0x1680, .range 0x2000 0x200a,
   .range 0x2028 0x2029, .single 0x202f, .single 0x205f, .single 0x3000, .single 0xfeff
    ].foldr Class.union .empty

def Class.dot (all : Bool) : Class :=
  if all then .any else .neg Class.terminator

namespace Reader

def hexadecimal : Nat → List Nat → Option (Nat × List Nat)
  | 0, rest => some (0, rest)
  | n + 1, d :: tail => do
      let digit ← Source.hexDigit d
      let (low, rest) ← hexadecimal n tail
      return (digit * 16 ^ n + low, rest)
  | _, _ => none

def bracedCode (seen : Bool) (value : Nat) : List Nat → Option (Nat × List Nat)
  | [] => none
  | 125 :: rest => if seen then some (value, rest) else none
  | c :: rest => do
      let digit ← Source.hexDigit c
      let n := 16 * value + digit
      _root_.guard (n < 0x110000)
      bracedCode true n rest

-- Only adjacent four-hex-digit escapes form a surrogate pair in u mode.
-- Braced escapes denote individual code points even at surrogate values.
def unicodeEscape (unicode : Bool) : List Nat → Option (Nat × List Nat)
  | 123 :: tail => if unicode then bracedCode false 0 tail else none
  | raw => do
      let (first, rest) ← hexadecimal 4 raw
      if unicode && highSurrogate first then
        if let 92 :: 117 :: tail := rest then
          if let some (second, after) := hexadecimal 4 tail then
            if lowSurrogate second then return (combine first second, after)
      return (first, rest)

/- Backreferences and legacy octal escapes are outside the language.
   Assertions are parsed separately. Inside a bracket class, backslash-b
   means U+0008 and backslash-B is an identity escape without u. -/
def escape (unicode inside : Bool) : List Nat → Option (Class × List Nat)
  | [] => none
  | 100 :: tail => some (.digit, tail)
  | 68 :: tail => some (.neg .digit, tail)
  | 119 :: tail => some (.word, tail)
  | 87 :: tail => some (.neg .word, tail)
  | 115 :: tail => some (.space, tail)
  | 83 :: tail => some (.neg .space, tail)
  | 116 :: tail => some (.single 9, tail)
  | 110 :: tail => some (.single 10, tail)
  | 118 :: tail => some (.single 11, tail)
  | 102 :: tail => some (.single 12, tail)
  | 114 :: tail => some (.single 13, tail)
  | 98 :: tail => if inside then some (.single 8, tail) else none
  | 66 :: tail => if inside && !unicode then some (.single 66, tail) else none
  | 48 :: tail =>
      if tail.head?.any Source.decimalDigit then none else some (.single 0, tail)
  | 99 :: c :: tail => do
      _root_.guard ((65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122))
      return (.single (c % 32), tail)
  | 120 :: tail => do
      let (n, rest) ← hexadecimal 2 tail
      return (.single n, rest)
  | 117 :: tail => do
      let (n, rest) ← unicodeEscape unicode tail
      return (.single n, rest)
  | c :: tail => do
      _root_.guard (!unicode || inside || c != 45)
      _root_.guard ([36,40,41,42,43,45,46,47,63,91,92,93,94,123,124,125].contains c)
      return (.single c, tail)

def classAtom (unicode : Bool) : List Nat → Option (Class × List Nat)
  | [] | 93 :: _ => none
  | 92 :: tail => escape unicode true tail
  | k :: tail => some (.single k, tail)

def endpoint : Class → Option Nat
  | .range lo hi => if lo == hi then some lo else none
  | _ => none

def classRange (unicode : Bool) (src : List Nat) : Option (Class × List Nat) := do
  let (lhs, rest) ← classAtom unicode src
  match rest with
  | 45 :: 93 :: _ => return (lhs, rest)
  | 45 :: tail => do
      let (rhs, after) ← classAtom unicode tail
      let lo ← endpoint lhs
      let hi ← endpoint rhs
      _root_.guard (lo ≤ hi)
      return (.range lo hi, after)
  | _ => return (lhs, rest)

def classBody (unicode : Bool) : Nat → List Nat → Option (Class × List Nat)
  | _, 93 :: tail => some (.empty, tail)
  | 0, _ => none
  | n + 1, src => do
      let (lhs, rest) ← classRange unicode src
      let (rhs, after) ← classBody unicode n rest
      return (.union lhs rhs, after)

def bracket (unicode : Bool) : List Nat → Option (Class × List Nat)
  | 94 :: src => do
      let (cls, rest) ← classBody unicode src.length src
      return (.neg cls, rest)
  | src => classBody unicode src.length src

end Reader

end ECMA.RegExp
