import Jsx
import ObjectLocalSyntax

/- Pairs a private, fixed JSX factory in the TSX and emitted JS with one
   exported renderer and its affine contract. Intrinsics have lower-case
   ASCII names (optionally namespaced), never component lookups. Text
   and quoted attributes use the JSX decoder. Braced string expressions
   and JS literals instead use ordinary escapes. Arbitrary spreads,
   computed keys, comments and recovery of malformed JSX are excluded. -/
namespace ECMA.JSX
open Source

namespace Reader

def sourceFactory : String := "declare global {
    namespace JSX {
        type Element = bigint;
        interface IntrinsicElements { [name: string]: { value?: bigint; \"xml:lang\"?: string }; }
    }
}

function h(tag: string, props: { value?: bigint; \"xml:lang\"?: string } | null, ...children: (bigint | string)[]): bigint {
    return children.reduce<bigint>((a, b) => a * 2n + (typeof b === \"string\" ? BigInt(b.length) : b),
        (props?.value ?? 0n) + BigInt(props?.[\"xml:lang\"]?.length ?? 0));
}

const Fragment = \"fragment\";"

def emittedFactory : String := "function h(tag, props, ...children) {
    return children.reduce((a, b) => a * 2n + (typeof b === \"string\" ? BigInt(b.length) : b), (props?.value ?? 0n) + BigInt(props?.[\"xml:lang\"]?.length ?? 0));
}
const Fragment = \"fragment\";"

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
private def skipPrefix : List Nat → List Nat → Option (List Nat)
  | [], tail => some tail
  | c :: cs, d :: ds => if c == d then skipPrefix cs ds else none
  | _, _ => none

private def afterFactory (typed : Bool) (text : List Nat) : Option (List Nat) := do
  let canonical := letters (if typed then sourceFactory else emittedFactory)
  if let some next := skipPrefix canonical text then return next
  let (factory, rest) ← splitExport [] text
  _root_.guard (clean 0 false false factory)
  let template ← lex canonical
  _root_.guard ((← lex factory) == template)
  return rest

private def number : Token → Bool
  | .word w => !numberHead w || w == letters "0n" ||
    (w.getLast? == some 110 && w.head? != some 48 && w.dropLast.all decimalDigit)
  | _ => true

private def items (raw : List Nat) : Option (List Item) := do
  _root_.guard (clean 0 false false raw)
  let ts ← lex raw
  _root_.guard (ts.all number)
  group [] [] ts

private def permitted (id : Ident) : Bool :=
  !["h", "Fragment", "BigInt", "JSX"].any (fun k => id == letters k)

private def entry (typed : Bool) (raw : List Nat) :
    Option (Objects.Locals.Reader.Entry × Ident) := do
  let e ← Objects.Locals.Reader.entry typed raw.length (← items raw)
  let some input := e.input | none
  _root_.guard (permitted e.name && permitted input && input != e.name &&
    input != e.name ++ letters "_ensures")
  return (e, input)

private def term (x : Ident) (fuel : Nat) (es : List Item) :=
  Objects.Locals.Reader.term fuel (some x) es

private def lowerName (n : Ident) : Bool :=
  n.head?.any (fun c => 97 ≤ c && c ≤ 122) &&
  n.all (fun c => c < 128 && (wordUnit c || c == 45) && c != 36)

private def intrinsic (tag : Ident) : Bool :=
  match tag.splitOn 58 with
  | [s] => lowerName s
  | [ns, s] => lowerName ns && lowerName s
  | _ => false

private def property (x : Ident) (fuel : Nat) : List Item → Option (Field Formula)
  | .word key :: .punct 58 :: expr => do
    _root_.guard (key == letters "value")
    return .value (← term x fuel expr)
  | [.quoted key, .punct 58, .quoted s] => do
    _root_.guard (key == letters "xml:lang")
    return .language (← Source.decode s)
  | _ => none

private def fields (x : Ident) (fuel : Nat) (raw : List Item) : Option (List (Field Formula)) :=
  if raw.isEmpty then some [] else (raw.splitOnP (Item.atCode 44)).mapM (property x fuel)

private def unique (fs : List (Field Formula)) : Bool :=
  (fs.map (fun f => match f with | .value _ => true | .language _ => false)).eraseDups.length == fs.length

private def attrs (x : Ident) (fuel : Nat) : List Item → Option Attributes
  | [] => some []
  | .word name :: .punct 61 :: .group 123 expr :: rest => do
    _root_.guard (name == letters "value")
    return .direct (.value (← term x fuel expr)) :: (← attrs x fuel rest)
  | .word ns :: .punct 58 :: .word key :: .punct 61 :: .quoted s :: rest => do
    _root_.guard (ns == letters "xml" && key == letters "lang" && !s.contains 92)
    return .direct (.language (← Text.literal s)) :: (← attrs x fuel rest)
  | .word ns :: .punct 58 :: .word key :: .punct 61 :: .group 123 [.quoted s] :: rest => do
    _root_.guard (ns == letters "xml" && key == letters "lang")
    return .direct (.language (← Source.decode s)) :: (← attrs x fuel rest)
  | .group 123 [.punct 46, .punct 46, .punct 46, .group 123 members] :: rest => do
    let fs ← fields x fuel members
    _root_.guard (unique fs)
    return .spread fs :: (← attrs x fuel rest)
  | _ => none

private def openTag (x : Ident) (s : List Nat) : Option (Tag × Attributes) := do
  let (name, suffix) := s.span fun c => !space c && c != 123
  _root_.guard (intrinsic name)
  let as ← attrs x s.length (← items suffix)
  _root_.guard (unique (as.filterMap fun a => match a with
    | .direct p => some p
    | .spread _ => none))
  return (.intrinsic name, as)

private def closeTag (t : Tag) (s : List Nat) : Bool :=
  match t with
  | .fragment => s.isEmpty
  | .intrinsic name => s == name

private def expressionChild (x : Ident) (s : List Nat) : Option (Tree Attributes) := do
  let raw ← items s
  if let [.quoted value] := raw then
    return .text (← Source.decode value)
  return .expr (← term x s.length raw)

-- A quoted '>' in an attribute and a quoted '}' inside a braced
-- expression are part of the literal. Unterminated quotes fail closed.
private def before (stop quote : Nat) (escaped : Bool) (acc : List Nat) :
    List Nat → Option (List Nat × List Nat)
  | [] => none
  | c :: cs =>
    if quote != 0 then
      before stop (if !escaped && c == quote then 0 else quote)
        (!escaped && c == 92) (c :: acc) cs
    else if c == stop then some (acc.reverse, cs)
    else before stop (if c == 34 || c == 39 then c else 0) false (c :: acc) cs

mutual
  private def element (x : Ident) : Nat → List Nat → Option (Tree Attributes × List Nat)
    | 0, _ => none
    | fuel + 1, 60 :: rest => do
      let (header, tail) ← before 62 0 false [] rest
      if header.isEmpty then
        let (cs, more) ← children x fuel .fragment tail
        return (.node .fragment [] cs, more)
      let closed := header.getLast? == some 47
      let (tag, as) ← openTag x (if closed then header.dropLast else header)
      if closed then return (.node tag as .nil, tail)
      let (cs, more) ← children x fuel tag tail
      return (.node tag as cs, more)
    | _, _ => none
  private def children (x : Ident) : Nat → Tag → List Nat → Option (Forest Attributes × List Nat)
    | 0, _, _ => none
    | _ + 1, t, 60 :: 47 :: rest => do
      let (name, 62 :: tail) := rest.span (· != 62) | none
      _root_.guard (closeTag t name)
      return (.nil, tail)
    | fuel + 1, t, 60 :: rest => do
      let (c, more) ← element x fuel (60 :: rest)
      let (cs, tail) ← children x fuel t more
      return (.cons c cs, tail)
    | fuel + 1, t, 123 :: rest => do
      let (s, more) ← before 125 0 false [] rest
      let c ← expressionChild x s
      let (cs, tail) ← children x fuel t more
      return (.cons c cs, tail)
    | fuel + 1, t, c :: rest => do
      let (s, more) := (c :: rest).span fun n => n != 60 && n != 123
      let str ← Text.child s
      let (cs, tail) ← children x fuel t more
      return (if str.isEmpty then cs else .cons (.text str) cs, tail)
    | _, _, _ => none
end

def source (text : List Nat) : Option File := do
  let body ← afterFactory true text
  let (head, rest) := body.span (· != 60)
  -- A semicolon may terminate a character reference inside the JSX.
  -- Consume the element before checking the statement terminator.
  let .word _ :: .word _ :: .word _ :: .punct 40 :: .word binder :: _ ← lex head | none
  let (.node tag as cs, suffix) ← element binder (rest.length + 1) rest | none
  -- Group the signature and contract independently. Preserve the
  -- newline-sensitive return production in the masked body.
  let (e, x) ← entry true (head ++ letters " __jsx" ++ suffix)
  let [.word ret, .word hole, .punct 59] := e.code | none
  _root_.guard (x == binder && ret == letters "return" && hole == letters "__jsx")
  return ⟨e.name, x, tag, as, cs, e.post⟩

private def jsTag : Item → Option Tag
  | .word name => do
    _root_.guard (name == letters "Fragment")
    return .fragment
  | .quoted name => do
    _root_.guard (intrinsic name)
    return .intrinsic name
  | _ => none

private def argument (x : Ident) (fuel : Nat) : Item → Option Argument
  | .word k => if k == letters "null" then some none else none
  | .group 123 members => do return some (← fields x fuel members)
  | _ => none

mutual
  private def expression (x : Ident) : Nat → List Item → Option (Tree Argument)
    | 0, _ => none
    | fuel + 1, [.word name, .group 40 args] => do
      _root_.guard (name == letters "h")
      let [tag] :: [props] :: rest := args.splitOnP (Item.atCode 44) | none
      return .node (← jsTag tag) (← argument x fuel props) (← arguments x fuel rest)
    | _ + 1, [.quoted s] => do
      return .text (← Source.decode s)
    | fuel + 1, raw => do return .expr (← term x fuel raw)
  private def arguments (x : Ident) : Nat → List (List Item) → Option (Forest Argument)
    | 0, _ => none
    | _ + 1, [] => some .nil
    | fuel + 1, a :: rest => do
      return .cons (← expression x fuel a) (← arguments x fuel rest)
end

def emission (text : List Nat) : Option Emitted := do
  let body ← afterFactory false text
  let (e, x) ← entry false body
  let [.word ret, .word fn, .group 40 args, .punct 59] := e.code | none
  _root_.guard (ret == letters "return")
  let .node tag p cs ← expression x body.length [.word fn, .group 40 args] | none
  return ⟨e.name, x, tag, p, cs, e.post⟩

end Reader

def readTS := Reader.source
def readJS := Reader.emission

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f.lowered

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if g = f.lowered then some f else none

def check (ts js : List Nat) := (readPair ts js).any File.verify

def executeTS (ts : List Nat) (x : Int) := (readTS ts).map (·.execute x)
def executeJS (js : List Nat) (x : Int) := (readJS js).map (·.execute x)

def Executed (ts js : List Nat) (o : Observation) :=
  ∃ calls, executeTS ts o.input = some ⟨.big o.result, calls⟩ ∧
           executeJS js o.input = some ⟨.big o.result, calls⟩

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x, Executed ts js (f.observe x) ∧ f.holds (f.observe x) = true

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  Executed ts js o ∧ f.holds o = false

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨a, source, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b, emission, checked⟩ := Option.bind_eq_some_iff.mp rest
    split at checked
    · cases checked
      subst b
      exact ⟨source, emission⟩
    contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

theorem Corresponds.execution (pair : Corresponds ts js f) (x : Int) :
    executeTS ts x = executeJS js x := by
  simp [executeTS, executeJS, pair.1, pair.2, File.compile]

theorem Corresponds.executed (pair : Corresponds ts js f) (x : Int) :
    Executed ts js (f.observe x) := by
  refine ⟨(f.execute x).calls, ?_⟩
  change executeTS ts x = _ ∧ executeJS js x = _
  rw [← pair.execution, ← f.executed]
  simp [executeTS, pair.1]

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js :=
  ⟨f, pair, fun x => ⟨pair.executed x, f.verify_iff.mp verified x⟩⟩

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  refine ⟨?_, failed⟩
  rw [eq]
  exact pair.executed _

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  have yes := (all o.input).2
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, all⟩
    have yes := file.verify_iff.mpr fun x => (all x).2
    simp [check, readPair_iff.mpr pair, yes]

end ECMA.JSX
