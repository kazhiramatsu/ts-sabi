import ObjectEnum
import ObjectLocalSyntax

/- TypeScript declaration constants and emitted JavaScript assignment
   forms are decoded independently. One ordinary, non-exported enum is
   admitted. The private binding cannot be shadowed by function inputs.
   No const enum inlining, merging, escapes or runtime initializer calls. -/
namespace ECMA.Objects.Enums
open Source

namespace Reader
open Locals.Reader (binding scalar)

def units (name : Ident) := name.map Nat.toUInt16

private def clean : Token → Bool
  | .word w =>
    if !numberHead w then true else
    let digits := if w.getLast? == some 110 then w.dropLast else w
    digits == [48] || (digits.head? != some 48 && digits.all decimalDigit)
  | .quoted raw => raw.all (fun c => 32 ≤ c && c < 127)
  | _ => true

-- A gap before '=' cannot turn '< =' or '> =' into a comparison.
private def tight : List Token → Bool
  | .punct 60 :: .gap :: .punct 61 :: _ | .punct 62 :: .gap :: .punct 61 :: _ => false
  | _ :: rest => tight rest
  | [] => true

def items (text : List Nat) : Option (List Item) := do
  _root_.guard (text.all fun c => c < 128 && ![35,47,92,96].contains c)
  let tokens ← lex text
  _root_.guard (tokens.all clean && tight tokens)
  group [] [] tokens

def enumName (name : Ident) := binding name && name != letters "BigInt"

def memberName (name : Ident) :=
  !name.isEmpty && !numberHead name && name.all wordUnit && name != letters "__proto__"

private def word (n : Int) := BitVec.ofInt 32 n
private def shift (n : Int) := (word n).toNat % 32

-- Intermediate integer results must stay in the supported interval.
-- Signed bit operations use 32-bit words. The shift count is masked.
def calculate (l r : Int) : Scalar.Binary → Option Atom
  | .add => Atom.numeric (l + r)
  | .sub => Atom.numeric (l - r)
  | .mul => do
    _root_.guard (!(l == 0 && r < 0 || l < 0 && r == 0))
    Atom.numeric (l * r)
  | .rem => do
    _root_.guard (r != 0 && !(l < 0 && l.tmod r == 0))
    Atom.numeric (l.tmod r)
  | .bitAnd => Atom.numeric ((word l) &&& (word r)).toInt
  | .bitOr => Atom.numeric ((word l) ||| (word r)).toInt
  | .bitXor => Atom.numeric ((word l) ^^^ (word r)).toInt
  | .shl => Atom.numeric ((word l).shiftLeft (shift r)).toInt
  | .shr => Atom.numeric ((word l).sshiftRight (shift r)).toInt
  | .ushr => Atom.numeric ((word l).ushiftRight (shift r)).toNat
  | _ => none

def literal : Scalar.Expr → Option Atom
  | .natural _ n => Atom.numeric n
  | .neg (.natural _ n) => do
    _root_.guard (n != 0)
    Atom.numeric (-(Int.ofNat n))
  | .str s => some (.text s)
  | _ => none

def constant (owner : Ident) (prior : List (Ident × Atom)) : Scalar.Expr → Option Atom
  | .grouped e => constant owner prior e
  | .var id => prior.lookup id
  | .field (.var id) name => do
    _root_.guard (id == owner)
    prior.lookup name
  | .pos e => do
    let .number i ← constant owner prior e | none
    return .number i
  | .neg e => do
    let .number i ← constant owner prior e | none
    _root_.guard (i.val != 0)
    Atom.numeric (-i.val)
  | .bitNot e => do
    let .number i ← constant owner prior e | none
    Atom.numeric (~~~word i.val).toInt
  | .binary op a b => do
    match ← constant owner prior a, ← constant owner prior b with
    | .number l, .number r => calculate l.val r.val op
    | .text l, .text r =>
      if op == .add then some (.text (l ++ r)) else none
    | _, _ => none
  | e => literal e

structure Declaration where
  name : Ident
  init : Option Scalar.Expr

private def declaration (fuel : Nat) : List Item → Option Declaration
  | [.word name] => some ⟨name, none⟩
  | .word name :: .punct 61 :: expr => do return ⟨name, some (← scalar fuel expr)⟩
  | _ => none

def initializer (owner : Ident) (prior : List (Ident × Atom)) : Option Scalar.Expr → Option Atom
  | some e => constant owner prior e
  | none =>
    match prior with
    | [] => Atom.numeric 0
    | (_, .number i) :: _ => Atom.numeric (i.val + 1)
    | (_, .text _) :: _ => none

def resolve (owner : Ident) (prior : List (Ident × Atom)) :
    List Declaration → Option (List Member)
  | [] => some []
  | decl :: rest => do
    _root_.guard (memberName decl.name && decl.name != owner && (prior.lookup decl.name).isNone)
    let a ← initializer owner prior decl.init
    let more ← resolve owner ((decl.name, a) :: prior) rest
    return ⟨units decl.name, a⟩ :: more

def typedEnum (fuel : Nat) (raw : List Item) :
    Option (Ident × List Member × List Item) := do
  let .word kw :: .word name :: .group 123 body :: rest := raw | none
  _root_.guard (kw == letters "enum" && enumName name && !body.isEmpty)
  let entries := if body.getLast?.any (Item.atCode 44) then body.dropLast else body
  let members ← (entries.splitOnP (Item.atCode 44)).mapM (declaration fuel)
  return (name, ← resolve name [] members, rest)

-- A later omitted member increments the preceding integer. A string
-- member cannot supply the counter for an omitted initializer.
theorem next_integer (owner name : Ident) (i : Integer) (prior : List (Ident × Atom)) :
    initializer owner ((name, .number i) :: prior) none = Atom.numeric (i.val + 1) := rfl

theorem after_text (owner name : Ident) (v : Units) (prior : List (Ident × Atom)) :
    initializer owner ((name, .text v) :: prior) none = none := rfl

-- The emitter must assign through the *same* enum twice, with
-- identical forward and reverse names, for a numeric member. Neither
-- a single numeric store nor a double string store is an enum emission.
def emittedMember (fuel : Nat) (owner : Ident) : List Item → Option Member
  | [.word base, .group 91 [.quoted key], .punct 61, .quoted value] => do
    _root_.guard (base == owner && memberName key && key != owner)
    return ⟨units key, .text (units value)⟩
  | [.word base, .group 91 (.word inner :: .group 91 [.quoted key] :: .punct 61 :: expr),
      .punct 61, .quoted reverse] => do
    _root_.guard (base == owner && inner == owner && key == reverse &&
      memberName key && key != owner)
    let .number i ← literal (← scalar fuel expr) | none
    return ⟨units key, .number i⟩
  | _ => none

def emittedEnum (fuel : Nat) (raw : List Item) :
    Option (Ident × List Member × List Item) := do
  let .word kw :: .word name :: .punct 59 ::
      .group 40 [.word funKw, .group 40 [.word param], .group 123 body] ::
      .group 40 [.word ref, .orOp, .group 40 [.word target, .punct 61, .group 123 []]] ::
      .punct 59 :: rest := raw | none
  _root_.guard (kw == letters "var" && enumName name && funKw == letters "function" &&
    param == name && ref == name && target == name)
  let statements := body.splitOnP (Item.atCode 59)
  let some [] := statements.getLast? | none
  let members ← statements.dropLast.mapM (emittedMember fuel name)
  _root_.guard (!members.isEmpty && decide (members.map Member.name).Nodup)
  return (name, members, rest)

theorem numeric_shape {fuel : Nat} {owner : Ident} {stmt : List Item} {name : Units} {i : Integer}
    (ok : emittedMember fuel owner stmt = some ⟨name, .number i⟩) :
    ∃ key expr, name = units key ∧
      stmt = [.word owner, .group 91 (.word owner :: .group 91 [.quoted key] :: .punct 61 :: expr),
        .punct 61, .quoted key] ∧ (scalar fuel expr).bind literal = some (.number i) := by
  unfold emittedMember at ok
  split at ok
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
  · rename_i base inner key expr reverse
    obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨raw,found,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨a,parsed,eq⟩ := Option.bind_eq_some_iff.mp rest
    simp [_root_.guard] at guarded
    split at eq
    · cases eq
      exact ⟨key, expr, rfl, by simp [guarded.1, guarded.2.1, guarded.2.2.1],
        by simp [found,parsed]⟩
    · contradiction
  · contradiction

theorem text_shape {fuel : Nat} {owner : Ident} {stmt : List Item} {name v : Units}
    (ok : emittedMember fuel owner stmt = some ⟨name, .text v⟩) :
    ∃ key raw, name = units key ∧ v = units raw ∧
      stmt = [.word owner, .group 91 [.quoted key], .punct 61, .quoted raw] := by
  unfold emittedMember at ok
  split at ok
  · rename_i base key raw
    obtain ⟨_,guarded,eq⟩ := Option.bind_eq_some_iff.mp ok
    simp [_root_.guard] at guarded
    cases eq
    exact ⟨key, raw, rfl, rfl, by rw [guarded.1]⟩
  · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    split at eq <;> cases eq
  · contradiction

end Reader
end ECMA.Objects.Enums
