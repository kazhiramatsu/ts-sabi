import Surface

/- ECMA-262 §13.16.1. Mark comma operators in expression contexts,
   leaving argument separators, declarations and arrow parameters alone.
   The ordinary scalar parser already handles the precedence of each
   AssignmentExpression. An empty word is reserved internally and rejected
   on input. It cannot become a user binding. -/
namespace ECMA.Sequences
open Source

private def one (items : List Item) : Option (List Item) := do
  if !items.any (Item.atCode 44) then return items
  let parts := items.splitOnP (Item.atCode 44)
  _root_.guard (!parts.any List.isEmpty)
  return [.word [], .group 40 items]

-- A parenthesis after a primary expression contains arguments. Following
-- return, typeof or if it contains a single expression, possibly a comma
-- expression. Dynamic callees and callbacks remain unsupported.
private def canCall : Item → Bool
  | .word w => w != letters "return" && w != letters "typeof" && w != letters "void" &&
      w != letters "if"
  | .quoted _ | .group 40 _ | .group 91 _ => true
  | _ => false

-- Each ?. receives a path of 1s and 2s prefixed by 0. Descending into a
-- group or return expression appends a 1 to the reverse path. Continuing
-- after the group or expression appends a 2. These names cannot collide
-- with decoded source identifiers or with a different optional operator.
private def mark : Nat → List Nat → Bool → List Item → Option (List Item)
  | _, _, _, [] => some []
  | 0, _, _, _ => none
  | _ + 1, _, _, .word [] :: _ | _ + 1, _, _, .word (0 :: _) :: _ => none
  | fuel + 1, path, true, .punct 63 :: .punct 46 :: rest => do
    let slot := 0 :: path
    let more ← match rest with
      | .word _ :: _ => do some (.punct 46 :: (← mark fuel (2 :: path) false rest))
      | .group 40 _ :: _ | .group 91 _ :: _ => mark fuel (2 :: path) true rest
      | _ => none
    return .punct 46 :: .word slot :: more
  | fuel + 1, path, afterValue, .group opening inside :: rest => do
    let body ← mark fuel (1 :: path) false inside
    let body ← if (opening == 40 && !afterValue) || opening == 91 then one body else some body
    let tail ← mark fuel (2 :: path) (opening == 40 || opening == 91) rest
    return .group opening body :: tail
  | fuel + 1, path, _, first :: rest => do
    if first.named "return" then
      let (before, after) := rest.span (fun t => !t.atCode 59)
      let body ← one (← mark fuel (1 :: path) false before)
      let tail ← mark fuel (2 :: path) false after
      return first :: (body ++ tail)
    return first :: (← mark fuel (2 :: path) (canCall first) rest)

def body (fuel : Nat) (items : List Item) : Option (List Item) := mark fuel [] false items

end ECMA.Sequences
