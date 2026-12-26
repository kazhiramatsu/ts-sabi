import Jsx
import ObjectLocalSyntax

/- The factory template fixes every operation, the parameter list,
   child conversion and dispatch. The reduce callback is affine in its
   accumulator and converted child. Private function components may appear
   after the fragment declaration in a dispatching module. An optional
   const UI shorthand object binds member references to these functions.
   A single type parameter constrained to bigint is erased in JS. -/
namespace ECMA.JSX.Reader
open Source

def withReducer (typed nullable dispatch : Bool) (callback absent : String) (flag := false) : String :=
  let extra := if flag then "; active?: boolean" else ""
  let global := if typed then "declare global {
    namespace JSX {
        type Element = bigint;
        interface IntrinsicElements { [name: string]: { value?: bigint; \"xml:lang\"?: string" ++ extra ++ " }; }
    }
}

" else ""
  let fn := if dispatch then " | ((props: { value: bigint }) => bigint)" else ""
  let signature := if typed then "function h(tag: string" ++ fn ++
    ", props: { value?: bigint; \"xml:lang\"?: string" ++ extra ++ " } | null, ...children: (bigint | string)[]): bigint {"
    else "function h(tag, props, ...children) {"
  let typeArg := if typed then "<bigint>" else ""
  let result := if dispatch then "const total = " else "return "
  let seed := if nullable then
    "props === null ? " ++ absent ++ " : (props.value ?? 0n) + BigInt(props[\"xml:lang\"]?.length ?? 0)"
    else "(props?.value ?? 0n) + BigInt(props?.[\"xml:lang\"]?.length ?? 0)"
  let seed := if flag then seed ++ " + (props?.active ? 1n : 0n)" else seed
  let call := if dispatch then
    "\n    return typeof tag === \"string\" ? total : tag({ value: total });" else ""
  global ++ signature ++ "\n    " ++ result ++ "children.reduce" ++ typeArg ++
    "((a, b) => " ++ callback ++ "," ++
    (if typed then "\n        " else " ") ++ seed ++ ");" ++ call ++ "\n}\n" ++
    (if typed then "\n" else "") ++ "const Fragment = \"fragment\";"

def prelude (typed nullable dispatch : Bool) (weight absent : String) (flag := false) :=
  withReducer typed nullable dispatch
    ("a * " ++ weight ++ " + (typeof b === \"string\" ? BigInt(b.length) : b)") absent flag

def sourceFactory := prelude true false false "2n" "0n"
def emittedFactory := prelude false false false "2n" "0n"

private def codeChar (c : Nat) : Bool :=
  c < 128 && ![35,47,92,96].contains c

-- No line terminator before the callback's arrow, or split punctuation
-- for an optional chain, nullish expression, spread or relation.
private def clean (quote : Nat) (escaped line : Bool) : List Nat → Bool
  | [] => quote == 0
  | c :: tail =>
    if quote != 0 then
      Text.scalar c &&
      clean (if !escaped && c == quote then 0 else quote) (!escaped && c == 92) false tail
    else if c == 34 || c == 39 then clean c false false tail
    else
      codeChar c && !(line && c == 61 && tail.head? == some 62) &&
      !(tail.head?.any space &&
        (([60,62].contains c && (tail.dropWhile space).head? == some 61) ||
         (c == 63 && (tail.dropWhile space).head?.any (fun n => n == 46 || n == 63)) ||
         (c == 46 && (tail.dropWhile space).head? == some 46))) &&
      clean 0 false (space c && (line || lineEnd c)) tail

private def splitExport (acc : List Nat) : List Nat → Option (List Nat × List Nat)
  | [] => none
  | 101 :: 120 :: 112 :: 111 :: 114 :: 116 :: more =>
    if more.head?.any space then some (acc.reverse, letters "export" ++ more) else none
  | c :: cs => splitExport (c :: acc) cs

-- The canonical prelude ends at a semicolon. Matching it directly
-- avoids lexing both copies in the usual certificate. Other layouts
-- must match the full prelude as tokens, including significant gaps.
def skipPrefix : List Nat → List Nat → Option (List Nat)
  | [], tail => some tail
  | c :: cs, d :: ds => if c == d then skipPrefix cs ds else none
  | _, _ => none

private def number : Token → Bool
  | .word w => !numberHead w || w == letters "0n" ||
    (w.getLast? == some 110 && w.head? != some 48 && w.dropLast.all decimalDigit)
  | _ => true

def items (raw : List Nat) : Option (List Item) := do
  _root_.guard (clean 0 false false raw)
  let ts ← lex raw
  _root_.guard (ts.all number)
  group [] [] ts

private def permitted (id : Ident) : Bool :=
  !["h", "Fragment", "BigInt", "JSX"].any (fun k => id == letters k)

structure Context where
  factory : Factory
  components : List Component
  members : List Ident
  generic : List Ident

def Context.component (ctx : Context) (name : Ident) (member explicitType : Bool) : Option Tag := do
  _root_.guard ((!member || ctx.members.contains name) && (!explicitType || ctx.generic.contains name))
  let f ← ctx.components.find? (·.name == name)
  return ⟨ctx.factory, if member then .member f else .component f⟩

private def coefficient (ts : List Token) : Option (Int × List Token) := do
  let (neg, tail) := match ts with
    | .punct 45 :: rest => (true, rest)
    | _ => (false, ts)
  let .word w :: rest := tail | none
  _root_.guard (numberHead w && number (.word w))
  let n := Int.ofNat (← bigint w)
  return (if neg then -n else n, rest)

private def matchTokens : List Token → List Token → Option (List Int × List Token)
  | [], raw => some ([], raw)
  | t :: templ, raw => do
    if t == .word (letters "absent") then
      let (k, rest) ← coefficient raw
      let (more, tail) ← matchTokens templ rest
      return (k :: more, tail)
    let head :: rest := raw | none
    _root_.guard (head == t)
    matchTokens templ rest

-- The only permitted use of b chooses the bigint child or the UTF-16
-- length of its string value. Its parentheses are part of the atom.
private def converted : List Item → Bool
  | [.word test, .word b, .equal true true, .quoted kind, .punct 63, .word conv,
      .group 40 [.word obj, .punct 46, .word key], .punct 58, .word value] =>
    test == letters "typeof" && b == letters "b" && kind == letters "string" &&
    conv == letters "BigInt" && obj == b && key == letters "length" && value == b
  | _ => false

-- The internal result token is introduced only for a complete, checked
-- conversion. Bare b, user-supplied result and all other names fail.
private def operands : Nat → List Item → Option (List Item)
  | _, [] => some []
  | fuel+1, .group 40 inner :: tail => do
    let arg ← if converted inner then some (.word (letters "result"))
      else (operands fuel inner).map (Item.group 40)
    return arg :: (← operands fuel tail)
  | fuel+1, .word w :: tail => do
    _root_.guard (w == letters "a" || numberHead w)
    return .word w :: (← operands fuel tail)
  | fuel+1, .punct op :: tail => do
    _root_.guard ([42,43,45].contains op)
    return .punct op :: (← operands fuel tail)
  | _, _ => none

private def readCallback (raw : List Token) : Option Formula := do
  _root_.guard (raw.all number)
  let fuel := raw.length + 1
  let expr ← Objects.Locals.Reader.scalar fuel (← operands fuel (← group [] [] raw))
  Objects.Locals.Reader.arithmetic {input := some (letters "a"),post := true} expr

private def makeFactory (nullable dispatch flag : Bool) (expr : Formula) (absent : Int) : Factory :=
  match expr with
  | .add (.scale w .input) .value =>
    if nullable then .nullable w absent dispatch else if flag then .flag w else .classic w
  | _ => .affine expr absent dispatch flag

private def policy (typed : Bool) (raw : List Token) : Option (Factory × List Token) := do
  let dispatch := raw.contains (.word (letters "total"))
  let nullable := raw.count (.word (letters "null")) > (if typed then 1 else 0)
  _root_.guard (!dispatch || nullable)
  let flag := !dispatch && raw.contains (.word (letters "active"))
  _root_.guard (!flag || !nullable)
  let template ← lex (letters (withReducer typed nullable dispatch "callback" "absent" flag))
  let (start,_ :: finish) := template.span (· != .word (letters "callback")) | none
  let ([],args) ← matchTokens start raw | none
  let (body,tail) := args.span (· != .punct 44)
  let expr ← readCallback body
  let (numbers,rest) ← matchTokens finish tail
  let absent ← match numbers with
    | [] => some 0
    | [n] => some n
    | _ => none
  return (makeFactory nullable dispatch flag expr absent,rest)

-- Delimit the candidate prelude without lexing following TSX as JS.
-- Accept it only if the complete template, including the fragment
-- declaration, passes the same token-level checks as a scalar module.
private def beforeBodies (acc : List Nat) : List Nat → Option (List Nat × List Nat)
  | [] => none
  | c :: cs => do
    if c == 70 && cs.take 7 == letters "ragment" then
      let (endOfDecl,59 :: tail) := cs.span (· != 59) | none
      return (acc.reverse ++ c :: endOfDecl ++ [59],tail)
    beforeBodies (c :: acc) cs

-- Match every fixed character on either side of the reducer and null
-- fallback. Only the two holes need tokenization. Keeping the large
-- template out of the returned expression makes kernel comparisons of
-- nested components inexpensive. Other layouts use the token reader.
private def callbackPrelude (typed nullable dispatch flag : Bool) (text : List Nat) :
    Option (Factory × List Nat) := do
  let model := letters (withReducer typed nullable dispatch "@" "#" flag)
  let (start,_ :: finish) := model.span (· != 64) | none
  let rest ← skipPrefix start text
  let (body,suffix) := rest.span (· != 44)
  let (absent,tail) ← if nullable then do
      let (middle,_ :: last) := finish.span (· != 35) | none
      let raw ← skipPrefix middle suffix
      let (literal,ending) := raw.span (· != 32)
      _root_.guard (clean 0 false false literal)
      let (n,[]) ← coefficient (← lex literal) | none
      pure (n,← skipPrefix last ending)
    else do pure (0,← skipPrefix finish suffix)
  _root_.guard (clean 0 false false body)
  let expr ← readCallback (← lex body)
  return (makeFactory nullable dispatch flag expr absent,tail)

def dispatchPrelude (typed : Bool) (text : List Nat) : Option (Factory × List Nat) := do
  if let some rest := skipPrefix (letters (prelude typed true true "2n" "1n")) text then
    return (.nullable 2 1 true,rest)
  if let some found := callbackPrelude typed true true false text then return found
  let (head,rest) ← beforeBodies [] text
  _root_.guard (clean 0 false false head)
  let (factory,[]) ← policy typed (← lex head) | none
  _root_.guard factory.dispatch
  return (factory,rest)

def componentParam (typed generic : Bool) : List Item → Option Ident
  | [.word p] => if typed then none else some p
  | [.word p, .punct 58, .group 123 [.word key, .punct 58, .word kind]] => do
    _root_.guard (typed && key == letters "value" && kind == letters (if generic then "T" else "bigint"))
    return p
  | _ => none

private def shorthand : List Item → Option Ident
  | [.word name] => some name
  | _ => none

private def typeParameter (typed : Bool) : List Item → Option (Bool × List Item)
  | .punct 60 :: .word t :: .word ext :: .word base :: .punct 62 :: rest => do
    _root_.guard (typed && t == letters "T" && ext == letters "extends" && base == letters "bigint")
    return (true, rest)
  | items => some (false, items)

-- The group checker consumes an exact postcondition immediately after
-- each private component. The ordinary reader consumes no extra tokens.
abbrev Following (α : Type) :=
  Nat → Component → List Item → Option (α × List Item)

def componentHeader (typed : Bool) (raw : List Item) :
    Option (Ident × Ident × Bool × List Item) := do
  let .word kw :: .word name :: params := raw | none
  _root_.guard (kw == letters "function" && permitted name &&
    Effect.Reader.binding name && name.head?.any (fun c => 65 ≤ c && c ≤ 90))
  let (generic, .group 40 args :: rest) ← typeParameter typed params | none
  let p ← componentParam typed generic args
  _root_.guard (permitted p && Effect.Reader.binding p && name != p)
  let body ← Objects.Locals.Reader.annotation typed "bigint" rest
  return (name,p,generic,body)

def declarations (typed : Bool) (factory : Factory) (next : Following α) :
    Nat → List Item → Option (Context × List α)
  | _, [] => some (⟨factory,[],[],[]⟩, [])
  | _, [.word kw, .word obj, .punct 61, .group 123 members, .punct 59] => do
    _root_.guard (kw == letters "const" && obj == letters "UI" && !members.isEmpty)
    let keys ← (members.splitOnP (Item.atCode 44)).mapM shorthand
    _root_.guard (keys.eraseDups.length == keys.length)
    return (⟨factory,[],keys,[]⟩, [])
  | fuel + 1, .word kw :: .word name :: params => do
    let (name,p,generic,.group 123 (.word ret :: terms) :: tail) ←
      componentHeader typed (.word kw :: .word name :: params) | none
    _root_.guard (ret == letters "return")
    let (expr, [.punct 59]) ← Scalar.parse fuel 1 terms | none
    let body ← Objects.Locals.Reader.arithmetic {target := some p} expr
    let fn : Component := ⟨name, p, body⟩
    let (o, rest) ← next fuel fn tail
    let (more, posts) ← declarations typed factory next fuel rest
    _root_.guard (more.components.all (·.name != name) && (more.members.isEmpty || name != letters "UI"))
    return ({ more with
      components := fn :: more.components
      generic := if generic then name :: more.generic else more.generic }, o :: posts)
  | _, _ => none

private def context (typed : Bool) (factory : Factory) (next : Following α) (fuel : Nat)
    (tail : List Token) : Option (Context × List α) := do
  _root_.guard ((factory.dispatch || tail.isEmpty) && tail.all number)
  let (ctx, posts) ← declarations typed factory next fuel (← group [] [] tail)
  _root_.guard (ctx.members.all fun name => ctx.components.any (·.name == name))
  return (ctx, posts)

def afterFactoryWith (typed : Bool) (after : Following α) (text : List Nat) :
    Option (Context × List α × List Nat) := do
  let canonical := letters (if typed then sourceFactory else emittedFactory)
  if let some next := skipPrefix canonical text then return (⟨.classic 2, [], [], []⟩, [], next)
  if let some next := skipPrefix (letters (prelude typed true false "2n" "1n")) text then
    return (⟨.nullable 2 1 false, [], [], []⟩, [], next)
  if let some next := skipPrefix (letters (prelude typed true true "2n" "1n")) text then
    let (bindings, rest) ← splitExport [] next
    _root_.guard (clean 0 false false bindings)
    let (ctx, posts) ← context typed (.nullable 2 1 true) after bindings.length (← lex bindings)
    return (ctx, posts, rest)
  if let some next := skipPrefix (letters (prelude typed false false "2n" "0n" true)) text then
    return (⟨.flag 2, [], [], []⟩, [], next)
  if let some (factory,rest) := callbackPrelude typed true true false text then
    let (bindings,tail) ← splitExport [] rest
    _root_.guard (clean 0 false false bindings)
    let (ctx,posts) ← context typed factory after bindings.length (← lex bindings)
    return (ctx,posts,tail)
  if let some (factory,rest) := callbackPrelude typed false false false text <|>
      callbackPrelude typed true false false text <|> callbackPrelude typed false false true text then
    return (⟨factory,[],[],[]⟩,[],rest)
  let (header, rest) ← splitExport [] text
  _root_.guard (clean 0 false false header)
  let (factory, tail) ← policy typed (← lex header)
  let (ctx, posts) ← context typed factory after header.length tail
  return (ctx, posts, rest)

def afterFactory (typed : Bool) (text : List Nat) : Option (Context × List Nat) := do
  let (ctx, _, rest) ← afterFactoryWith typed (fun _ _ tail => some ((), tail)) text
  return (ctx, rest)

def entry (ctx : Context) (typed : Bool) (raw : List Nat) :
    Option (Objects.Locals.Reader.Entry × Ident) := do
  let e ← Objects.Locals.Reader.entry typed raw.length (← items raw)
  let some input := e.input | none
  _root_.guard (permitted e.name && permitted input && input != e.name &&
    input != e.name ++ letters "_ensures" &&
    (ctx.members.isEmpty || (e.name != letters "UI" && input != letters "UI")) &&
    ctx.components.all fun f =>
      f.name != e.name && f.name != input && f.name != e.name ++ letters "_ensures")
  return (e, input)

end ECMA.JSX.Reader
