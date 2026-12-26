import SourceTemplate

/- Closed applications of generic data types. Parameters belong to their
   declaration. Only simple primitive arguments can be substituted, and a
   field name that happens to spell a parameter remains a field name. -/
namespace Source

structure CallableType where
  construct : Bool
  params : List (List Item)
  result : List Item

structure TypeDefinition where
  params : List (List Nat)
  terms : List Item
  callable : Option CallableType := none

abbrev TypeBindings := List (List Nat × TypeDefinition)

namespace TypeDefinition

private def primitive (w : List Nat) : Bool :=
  ["boolean", "bigint", "number", "string"].any fun tag => w == letters tag

-- A comma in Pair<T,U> is part of a type. Value parameters and property
-- names may have the same spelling as a type parameter.
private def split (inside : Bool) (current : List Item) (done : List (List Item)) :
    List Item → Option (List (List Item))
  | [] => if inside then none else some ((current.reverse :: done).reverse)
  | .punct 60 :: rest => if inside then none else split true (.punct 60 :: current) done rest
  | .punct 62 :: rest => if inside then split false (.punct 62 :: current) done rest else none
  | .punct 44 :: rest => if inside then split true (.punct 44 :: current) done rest
    else split false [] (current.reverse :: done) rest
  | t :: rest => split inside (t :: current) done rest

def parameters (args : List Item) := split false [] [] args

def arguments : List Item → Option (List (List Nat) × List Item)
  | .punct 60 :: ts => do
    let (items, tail) := ts.span (fun t => !t.atCode 62)
    let .punct 62 :: rest := tail | none
    guard (!items.isEmpty)
    let names ← (items.splitOnP (Item.atCode 44)).mapM fun part => do
      let [.word x] := part | none
      pure x
    return (names, rest)
  | ts => some ([], ts)

def header (tail : List Item) : Option (List (List Nat) × List Item) := do
  let (names, rest) ← arguments tail
  guard (decide names.Nodup && !names.any primitive && !names.contains (letters "readonly"))
  return (names, rest)

def applied : List Item → Option (List Nat × List (List Nat))
  | .word name :: ts => do
    let (args, []) ← arguments ts | none
    guard (!args.isEmpty && args.all primitive)
    return (name, args)
  | _ => none

def utilityName (name : List Nat) : Bool :=
  ["Pick","Omit","Readonly","Required","Record"].any fun w => name == letters w

def utility : List Item → Option (List Nat × List (List Item))
  | .word name :: .punct 60 :: tail => do
    guard (utilityName name)
    let (args,[.punct 62]) := tail.span fun t => !t.atCode 62 | none
    guard (!args.isEmpty && !args.any (Item.atCode 60))
    let parts := args.splitOnP (Item.atCode 44)
    guard (!parts.any List.isEmpty)
    return (name,parts)
  | _ => none

abbrev Substitution := List (List Nat × List Nat)

def fields (env : Substitution) : List Item → List Item
  | .punct 58 :: .word ty :: tail =>
    .punct 58 :: .word ((env.lookup ty).getD ty) :: fields env tail
  | t :: tail => t :: fields env tail
  | [] => []

theorem property (env : Substitution) (key ty : List Nat) (tail : List Item) :
    fields env (.word key :: .punct 58 :: .word ty :: tail) =
      .word key :: .punct 58 :: .word ((env.lookup ty).getD ty) :: fields env tail := by
  rfl

-- Parentheses are transparent, even when a formal shadows an outer
-- declaration. Fail on exhausted fuel instead of leaking an outer binding.
private def specialize (env : Substitution) : Nat → Item → Option Item
  | 0, _ => none
  | _, .word ty => some (.word ((env.lookup ty).getD ty))
  | _, .group 123 members => do
    -- A mapped key is bound inside its value type. Do not substitute
    -- a same-named formal into that occurrence or through its constraint.
    let group := if members.head?.any (·.named "readonly") then members.tail else members
    if let .group 91 (.word key :: .word op :: domain) :: _ := group then
      guard (op == letters "in" && (env.lookup key).isNone)
      guard (!domain.any fun t => match t with
        | .word n => (env.lookup n).isSome
        | _ => false)
    return .group 123 (fields env members)
  | fuel+1, .group 40 inner => do return .group 40 (← inner.mapM (specialize env fuel))
  | _, t => some t

def instantiate (d : TypeDefinition) (args : List (List Nat)) : Option (List Item) := do
  guard (d.params.length == args.length)
  if args.isEmpty then return d.terms
  d.terms.mapM (specialize (d.params.zip args) 64)

theorem arity {d : TypeDefinition} {args : List (List Nat)} {ts : List Item}
    (h : d.instantiate args = some ts) : d.params.length = args.length := by
  unfold instantiate at h
  by_cases same : d.params.length = args.length
  · exact same
  · simp [guard, same] at h
    cases h

end TypeDefinition
end Source
