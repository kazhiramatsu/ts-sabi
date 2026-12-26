import UMDModel

/- The three inputs are read separately. No .d.ts name, type, method,
   body or constructor is supplied to the script or JavaScript parser.
   The public shape of the return value comes from the actual object
   literal. A declaration-only namespace is never a runtime loader. -/
namespace ECMA.UMD
open Source

namespace Reader

private def token : Token → Bool
  | .word w => !numberHead w || w == letters "0n" ||
    (w.head? != some 48 && w.getLast? == some 110 && w.dropLast.all decimalDigit)
  | _ => true

private def textOK (line : Bool) : List Nat → Bool
  | [] => true
  | 61 :: 62 :: rest => !line && textOK false rest
  | c :: rest => c < 128 && ![35,47,92,96].contains c &&
    textOK (space c && (line || lineEnd c)) rest

def items (text : List Nat) : Option (List Item) := do
  _root_.guard (textOK false text)
  let ts ← lex text
  _root_.guard (ts.all token)
  group [] [] ts

private def globalName (id : Ident) :=
  Namespaces.Reader.spaceName id &&
    !["define", "globalThis", "factory", "NaN", "Infinity"].any (fun name => id == letters name)

inductive Form where
  | direct
  | space
  | slot
  deriving DecidableEq

private def method (form : Form) (raw : List Item) : Option Signature := do
  let terms ← match form with
    | .slot => some raw
    | .direct | .space => do
      let exported := raw.head?.any (Item.named "export")
      _root_.guard (form == .space || exported)
      let .word kw :: terms := if exported then raw.tail else raw | none
      _root_.guard (kw == letters "function")
      some terms
  let [.word name, .group 40 args, .punct 58, .word result] := terms | none
  _root_.guard (Namespaces.Reader.name name && !Effect.specName name && result == letters "bigint")
  return ⟨name, (← Namespaces.Reader.parameters true args).length⟩

def surface (aliasName : Ident) (form : Form) (raw : List Item) : Option Surface := do
  _root_.guard (globalName aliasName && !raw.isEmpty)
  let entries := raw.splitOnP (Item.atCode 59)
  let some [] := entries.getLast? | none
  let signatures ← entries.dropLast.mapM (method form)
  _root_.guard (decide (signatures.map Signature.name).Nodup)
  return ⟨aliasName, signatures⟩

def declaration (text : List Nat) : Option Surface := do
  let .word pub :: .word asKw :: .word space :: .word name :: .punct 59 :: rest
    ← items text | none
  _root_.guard (pub == letters "export" && asKw == letters "as" && space == letters "namespace")
  if let [.word out, .punct 61, .word target, .punct 59,
      .word decl, .word ns, .word localName, .group 123 block] := rest then
    _root_.guard (out == pub && decl == letters "declare" && ns == space &&
      globalName target && target == localName)
    return ← surface name .space block
  surface name .direct rest

mutual
  private def sameItem : Item → Item → Bool
    | .word x, .word y | .quoted x, .quoted y => x == y
    | .group x a, .group y b => x == y && sameItems a b
    | .equal s p, .equal t q => s == t && p == q
    | .punct x, .punct y => x == y
    | .arrow, .arrow | .andOp, .andOp => true
    | _, _ => false

  private def sameItems : List Item → List Item → Bool
    | [], [] => true
    | a :: xs, b :: ys => sameItem a b && sameItems xs ys
    | _, _ => false
end

-- Match only the fixed host declarations and loader tests. None of the
-- user function names, property lists or numeric expressions are fixed.
private def fixed (source : String) (raw : List Item) :=
  (items (letters source)).any (sameItems raw)

private def declarations (raw : List Item) : Option (Surface × List Item) := do
  let (common, .punct 59 :: rest) := raw.span (fun t => !t.atCode 59) | none
  let (amd, .punct 59 :: rest) := rest.span (fun t => !t.atCode 59) | none
  _root_.guard (fixed "declare var module: { exports: unknown } | undefined" common &&
    fixed "declare var define: { (deps: [], factory: () => unknown): void; amd: boolean; } | undefined" amd)
  let .word decl :: .word binding :: .word name :: .punct 58 :: .group 123 methods ::
    .punct 59 :: rest := rest | none
  _root_.guard (decl == letters "declare" && binding == letters "var")
  return (← surface name .slot methods, rest)

def loader (raw : List Item) : Option Ident := do
  let [.word cond, .group 40 common, .group 123 assign, .word alternate,
       .word cond2, .group 40 amd, .group 123 register, .word alternate2,
       .group 123 [.word globalObj, .punct 46, .word name, .punct 61, .word factory,
          .group 40 [], .punct 59]] := raw | none
  _root_.guard (cond == letters "if" && alternate == letters "else" &&
    cond2 == cond && alternate2 == alternate &&
    globalObj == letters "globalThis" && globalName name && factory == letters "factory")
  _root_.guard (fixed "typeof module === 'object' && module !== null" common &&
    fixed "module.exports = factory();" assign &&
    fixed "typeof define === 'function' && define.amd" amd &&
    fixed "define([], factory);" register)
  return name

private def parameter (typed : Bool) (name : Ident) (args : List Item) : Bool :=
  match args with
  | [.word id] => !typed && id == letters "factory"
  | [.word id, .punct 58, .group 40 [], .arrow, .word query, .word ty] =>
    typed && id == letters "factory" && query == letters "typeof" && ty == name
  | _ => false

private def key : List Item → Option Ident
  | [.word name] => do
    _root_.guard (Namespaces.Reader.name name && !Effect.specName name)
    return name
  | _ => none

def literal (raw : List Item) : Option (List Ident) := do
  let [.word ret, .group 123 props, .punct 59] := raw | none
  _root_.guard (ret == letters "return" && !props.isEmpty)
  let fields := props.splitOnP (Item.atCode 44)
  let fields := if fields.getLast?.any List.isEmpty then fields.dropLast else fields
  let keys ← fields.mapM key
  _root_.guard (!keys.isEmpty && decide keys.Nodup)
  return keys

def factoryBody (typed : Bool) (limit : Nat) : Nat → List Item → Option Factory
  | 0, _ => none
  | fuel + 1, raw => do
    if let .word kw :: .word id :: tail := raw then
      _root_.guard (kw == letters "function")
      let (fn, rest) ← Namespaces.Reader.function typed limit id tail
      let factory ← factoryBody typed limit fuel rest
      let entry : Namespaces.Entry :=
        {scope := [], name := id, exported := false, fn := some fn, classSide := false, blocks := []}
      return {factory with table := entry :: factory.table}
    return ⟨[], ← literal raw⟩

private def program (typed : Bool) (limit : Nat) (items : List Item) : Option Program := do
  let [.group 40 [.word fn, .group 40 args, .group 123 branch],
       .group 40 [.word fn2, .group 40 [], .group 123 body], .punct 59] := items | none
  _root_.guard (fn == letters "function" && fn2 == fn)
  let name ← loader branch
  _root_.guard (parameter typed name args)
  return ⟨name, ← factoryBody typed limit (body.length + 1) body⟩

def source (text : List Nat) : Option Typed := do
  let (localShape, script) ← declarations (← items text)
  return ⟨localShape, ← program true text.length script⟩

def emitted (text : List Nat) : Option Program := do
  let .quoted strict :: .punct 59 :: script ← items text | none
  _root_.guard (strict == letters "use strict")
  program false text.length script

end Reader

end ECMA.UMD
