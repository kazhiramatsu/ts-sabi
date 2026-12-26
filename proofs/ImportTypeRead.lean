import ImportType

/- The declaration module, typed script and emitted script have separate
   readers. In particular the JavaScript reader cannot reconstruct a name,
   argument or body using import metadata. -/
namespace ECMA.ImportTypes
open Source

namespace Reader

-- Only relative module specifiers need a slash in this grammar. Reject
-- comments, reference directives and escapes before lexical grouping.
private def safe : List Nat → Bool
  | [] => true
  | 46 :: 47 :: rest => safe rest
  | c :: rest => c < 128 && ![35,47,92,96].contains c && safe rest

private def token : Token → Bool
  | .word w => !numberHead w || w == letters "0n" ||
    (w.head? != some 48 && w.getLast? == some 110 && w.dropLast.all decimalDigit)
  | _ => true

def items (text : List Nat) : Option (List Item) := do
  _root_.guard (safe text)
  let raw ← lex text
  _root_.guard (raw.all token)
  group [] [] raw

private def binding (name : Ident) :=
  Namespaces.Reader.name name && !Effect.specName name &&
    (readType 1 [.word name]).isNone &&
    !["any", "object", "unknown", "intrinsic"].any (fun id => name == letters id)

def declarations (limit : Nat) (scope : Path) : Nat → List Item → Option Exports
  | _, [] => some []
  | 0, _ => none
  | left + 1, all => do
    -- Require explicit module exports. Inside an ambient namespace
    -- member declarations are public in the absence of an export list.
    let exported := all.head?.any (Item.named "export")
    _root_.guard (exported || !scope.isEmpty)
    let raw := if exported then all.tail else all
    let declared := raw.head?.any (Item.named "declare")
    let .word kind :: .word id :: rest := if declared then raw.tail else raw | none
    _root_.guard (binding id && (!declared || scope.isEmpty))
    let path := scope ++ [id]
    if kind == letters "namespace" then
      let .group 123 inner :: tail := rest | none
      let children ← declarations limit path left inner
      _root_.guard (!children.isEmpty)
      return ⟨path, none⟩ :: (children ++ (← declarations limit scope left tail))
    _root_.guard (kind == letters "type" && !declared)
    let .punct 61 :: defn := rest | none
    let (expr, .punct 59 :: tail) := defn.span fun i => !i.atCode 59 | none
    let ty ← readType limit expr
    return ⟨path, some ty⟩ :: (← declarations limit scope left tail)

def declaration (text : List Nat) : Option Exports := do
  let table ← declarations text.length [] text.length (← items text)
  _root_.guard (!table.isEmpty && decide (table.map Member.path).Nodup)
  return table

private def trimComma (items : List Item) :=
  if items.getLast?.any (Item.atCode 44) then items.dropLast else items

private def attributes (raw : List Item) : Option Mode := do
  let [.word keyword, .punct 58, .group 123 body] := trimComma raw | none
  _root_.guard (keyword == letters "with")
  let [.quoted key, .punct 58, .quoted value] := trimComma body | none
  _root_.guard (key == letters "resolution-mode")
  if value == letters "import" then return .esm
  if value == letters "require" then return .cjs
  none

private def qualified : List Item → Option Path
  | [.punct 46, .word id] => do
    _root_.guard (binding id)
    return [id]
  | .punct 46 :: .word id :: tail => do
    _root_.guard (binding id)
    return id :: (← qualified tail)
  | _ => none

def request (raw : List Item) : Option Request := do
  let .word kw :: .group 40 args :: path := raw | none
  _root_.guard (kw == letters "import")
  let (specifier, mode) ← match args with
    | [.quoted src] => some (src, Mode.inferred)
    | [.quoted src, .punct 44, .group 123 attrs] => do pure (src, ← attributes attrs)
    | _ => none
  return ⟨specifier, mode, ← qualified path⟩

def annotation (limit : Nat) (raw : List Item) : Option Annotation := do
  if let some ty := readType limit raw then return .primitive ty
  if let [.word id] := raw then
    _root_.guard (binding id)
    return .localName id
  return .direct (← request raw)

private def parameter (limit : Nat) (raw : List Item) : Option Parameter := do
  let .word name :: .punct 58 :: ty := raw | none
  _root_.guard (Namespaces.Reader.name name)
  return ⟨name, ← annotation limit ty⟩

private def parameters (limit : Nat) (items : List Item) : Option (List Parameter) := do
  if items.isEmpty then return []
  let args ← ((trimComma items).splitOnP (Item.atCode 44)).mapM (parameter limit)
  _root_.guard (decide (args.map Parameter.name).Nodup)
  return args

private def body (name : Ident) (args : List Parameter) (limit : Nat) (block : List Item) :
    Option Namespaces.Expr := do
  let expr ← Namespaces.Reader.returned limit block
  if Effect.ensures.isSuffixOf name then
    let result ← args.getLast?
    let .binary .eq left right := expr.ungroup | none
    let .var id := left.ungroup | none
    _root_.guard (id == result.name)
    return ← Namespaces.Reader.expression right
  Namespaces.Reader.expression expr

private def functionHead (raw : List Item) : Option (Bool × Ident × List Item) := do
  let exported := raw.head?.any (Item.named "export")
  let .word kw :: .word name :: tail := if exported then raw.tail else raw | none
  _root_.guard (kw == letters "function" && Namespaces.Reader.name name &&
    (!exported || !Effect.specName name))
  return (exported, name, tail)

def definitions (limit : Nat) : Nat → List Item → Option (List Definition)
  | _, [] => some []
  | 0, _ => none
  | left + 1, raw => do
    let (exported, name, .group 40 args :: .punct 58 :: tail) ← functionHead raw | none
    let (result, .group 123 block :: rest) := tail.span (fun item =>
      match item with | .group 123 _ => false | _ => true) | none
    let params ← parameters limit args
    let fn : Definition :=
      ⟨name, exported, params, ← annotation limit result, ← body name params limit block⟩
    return fn :: (← definitions limit left rest)

def sourceItems (limit : Nat) : Nat → List Item → Option SourceFile
  | 0, _ => none
  | left + 1, raw => do
    if raw.head?.any (Item.named "type") then
      let .word name :: .punct 61 :: defn := raw.tail | none
      _root_.guard (binding name)
      let (term, .punct 59 :: tail) := defn.span fun i => !i.atCode 59 | none
      let req ← request term
      let source ← sourceItems limit left tail
      return {source with aliases := ⟨name, req⟩ :: source.aliases}
    return ⟨[], ← definitions limit (raw.length + 1) raw⟩

def source (text : List Nat) : Option SourceFile := do
  sourceItems text.length text.length (← items text)

def emittedItems (limit : Nat) : Nat → List Item → Option Namespaces.Table
  | _, [] => some []
  | 0, _ => none
  | left + 1, raw => do
    let (exported, name, args) ← functionHead raw
    let (fn, rest) ← Namespaces.Reader.function false limit name args
    return ⟨[], name, exported, some fn, false, []⟩ :: (← emittedItems limit left rest)

def emitted (text : List Nat) : Option Namespaces.Table := do
  emittedItems text.length text.length (← items text)

end Reader

end ECMA.ImportTypes
