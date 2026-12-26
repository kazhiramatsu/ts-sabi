import EffectRead

/- The checked object modules have an interface in TypeScript and one
   exported function in both texts. Keep the original prefix byte-for-byte
   for its existing reader. That reader validates its entire input, so a
   split inside a comment, string or nested body cannot admit a program. -/
namespace ECMA.Objects.Post
open Source

private def divide (depth declarations : Nat) (acc : List Nat) :
    List Nat → Option (List Nat × List Nat)
  | [] => none
  | 123 :: rest => divide (depth + 1) declarations (123 :: acc) rest
  | 125 :: rest =>
    if depth == 1 && declarations == 1 then some ((125 :: acc).reverse, rest)
    else if depth == 1 then divide 0 (declarations - 1) (125 :: acc) rest
    else if depth == 0 then none
    else divide (depth - 1) declarations (125 :: acc) rest
  | c :: rest => divide depth declarations (c :: acc) rest

def split (typed : Bool) := divide 0 (if typed then 2 else 1) []

private def clean : Token → Bool
  | .word w => !numberHead w || w == letters "0n"
  | .quoted raw => raw.all (fun x => 32 ≤ x && x < 127)
  | _ => true

def parameter (typed : Bool) (name : Ident) (ty : String) : List Item → Bool
  | [.word id] => !typed && id == name
  | [.word id, .punct 58, .word kind] => typed && id == name && kind == letters ty
  | _ => false

def read (typed : Bool) (name : Ident) (suffix : List Nat) :
    Option (List (List Item) × Scalar.Expr) := do
  _root_.guard (suffix.all fun c => c < 128 && ![35,47,92,96].contains c)
  let tokens ← lex suffix
  _root_.guard (tokens.all clean)
  let .word fn :: .word predicate :: .group 40 args :: remaining ← group [] [] tokens | none
  _root_.guard (fn == letters "function" && predicate == name ++ letters "_ensures")
  let terms ← match typed, remaining with
    | true, [.punct 58, .word kind, .group 123 body] => do
      _root_.guard (kind == letters "boolean")
      some body
    | false, [.group 123 body] => some body
    | _, _ => none
  let .word ret :: expr := terms | none
  _root_.guard (ret == letters "return")
  let (e, [.punct 59]) ← Scalar.parse suffix.length 1 expr | none
  return (args.splitOnP (Item.atCode 44), e)

end ECMA.Objects.Post
