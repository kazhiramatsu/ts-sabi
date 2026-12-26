import JsxPrelude

/- A JSX-valued return is parsed in the environment of earlier private
   declarations. Strings and markup in the body stay out of the scalar
   header lexer. Each parser consumes a full expression, before we check
   the two explicit delimiters ending the declaration. -/
namespace ECMA.JSX.Reader
open Source

abbrev ReadBody (α : Type) :=
  Context → Ident → List Nat → Option (Tree α × List Nat)

structure Block (α β : Type) where
  context : Context
  layouts : List (Layout α)
  checks : List β
  exported : List Nat

-- The first brace in an annotated parameter is a type literal.
-- Only a brace followed by the return keyword begins this body.
private def bodyStart (acc : List Nat) : List Nat → Option (List Nat × List Nat)
  | [] => none
  | c :: cs => do
    if c == 123 then
      if let some raw := skipPrefix (letters "return") (cs.dropWhile space) then
        let (gap, body) := raw.span space
        _root_.guard (!raw.head?.any wordUnit && !gap.any lineEnd)
        return (acc.reverse, body)
    bodyStart (c :: acc) cs

private def takeEnd (raw : List Nat) : Option (List Nat) := do
  let 59 :: next := raw.dropWhile space | none
  let 125 :: tail := next.dropWhile space | none
  return tail

private def takeContract (fuel : Nat) (next : Following β) (fn : Component) (raw : List Nat) :
    Option (β × List Nat) := do
  if let some (result,[]) := next fuel fn [] then return (result,raw)
  let (decl,tail) := raw.span (· != 59)
  let rest ← takeEnd tail
  let (result,[]) ← next fuel fn (← items (decl ++ [59,125])) | none
  return (result,rest)

private def memberList (typed : Bool) (ctx : Context) (next : Following β) (raw : List Nat) :
    Option (Context × List Nat) := do
  let (vars,59 :: tail) := raw.span (· != 59) | none
  let (scope, []) ← declarations typed ctx.factory next 0 (← items (vars ++ [59])) | none
  _root_.guard (!scope.members.isEmpty && ctx.components.all (·.name != letters "UI") &&
    scope.members.all fun name => ctx.components.any (·.name == name))
  return ({ctx with members := scope.members}, tail.dropWhile space)

-- UI is a closed shorthand object initialized before any exported
-- call. Resolve an earlier declaration provisionally, then check every
-- member against the actual final object, including unused functions.
private def knownMember (names : List Ident) (tag : Tag) :=
  match tag.target with
  | .member f => names.contains f.name
  | _ => true

mutual
  private def membersOf (names : List Ident) : Tree α → Bool
    | .expr _ | .text _ => true
    | .node tag _ cs => knownMember names tag && membersOfChildren names cs
    | .nested tag attr cs =>
      knownMember names tag && membersOf names attr && membersOfChildren names cs
  private def membersOfChildren (names : List Ident) : Forest α → Bool
    | .nil => true
    | .cons a b => membersOf names a && membersOfChildren names b
    | .spread a b => membersOfChildren names a && membersOfChildren names b
end

private def blocks (typed : Bool) (compile : Tree α → Tree Argument)
    (parse : ReadBody α) (next : Following β) :
    Nat → Context → List (Layout α) → List Nat → Option (Block α β)
  | 0, _, _, _ => none
  | fuel + 1, ctx, ds, raw => do
    let text := raw.dropWhile space
    if !(text.take 8 == letters "function") then
      let (done,tail) ← if text.take 5 == letters "const" then memberList typed ctx next text
        else some (ctx,text)
      _root_.guard (tail.take 6 == letters "export" && !ds.isEmpty)
      return ⟨done,ds,[],tail⟩
    let (header,body) ← bodyStart [] text
    let (name,p,generic,[]) ← componentHeader typed (← items header) | none
    -- A parameter must not capture one of the statically resolved tags.
    _root_.guard (ctx.components.all fun f => f.name != name && f.name != p)
    let known := {ctx with members := ctx.components.map Component.name}
    let (tree,endOfBody) ← parse known p body
    let formula := exchange (compile tree).formula
    let fn : Component := ⟨name,p,formula⟩
    let (check,rest) ← takeContract (fuel+1) next fn (← takeEnd endOfBody)
    let fields := {ctx with
      components := ctx.components ++ [fn]
      generic := if generic then name :: ctx.generic else ctx.generic}
    let layouts := if tree.element then ⟨fn, tree⟩ :: ds else ds
    let result ← blocks typed compile parse next fuel fields layouts rest
    _root_.guard ((result.context.members.isEmpty || p != letters "UI") &&
      membersOf result.context.members tree)
    return {result with checks := check :: result.checks}

-- Preserve the scalar reader, including non-dispatching factories.
-- A JSX-valued component additionally requires dispatch in h.
def withBodies (typed : Bool) (compile : Tree α → Tree Argument)
    (parse : ReadBody α) (next : Following β) (text : List Nat) : Option (Block α β) := do
  if let some (ctx,checks,tail) := afterFactoryWith typed next text then
    return ⟨ctx,[],checks,tail⟩
  let (factory,rest) ← dispatchPrelude typed text
  blocks typed compile parse next (rest.length+1) ⟨factory,[],[],[]⟩ [] rest

end ECMA.JSX.Reader
