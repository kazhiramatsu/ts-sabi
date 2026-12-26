import ObjectComputedSpec
import ObjectLocalSyntax

/- A closed class pattern with two lexical Symbol declarations.
   Both readers check the computed names, declaration order, bodies of
   all setters, descriptor literal and the entire postcondition. -/
namespace ECMA.Objects.Computed
open Source

namespace Reader

private def clean : List Nat → Bool
  | [] => true
  | c :: rest =>
    c < 128 && ![35,47,92,96].contains c &&
    !(c == 46 && rest.head?.any space && (rest.dropWhile space).head? == some 46) &&
    !(c == 43 && rest.head?.any space && (rest.dropWhile space).head? == some 61) &&
    !(c == 63 && rest.head?.any space && (rest.dropWhile space).head? == some 63) &&
    clean rest

private def token : Token → Bool
  | .word w => !numberHead w || w == letters "2" || w == letters "0n" ||
    (w.getLast? == some 110 && w.head? != some 48 && w.dropLast.all decimalDigit)
  | .quoted raw => raw.all fun c => 32 ≤ c && c < 127
  | _ => true

private def valid (id : Ident) := Locals.Reader.binding id &&
  !["Symbol", "Packet", "Sink", "left", "right", "source", "target", "copy", "result",
    "total", "copiedLeft", "copiedRight", "calls"].any (fun name => letters name == id)

private def symbol (name : String) : List Item → Option (List Nat × List Item)
  | .word kw :: .word id :: .punct 61 :: .word sym :: .group 40 [.quoted raw] ::
      .punct 59 :: rest => do
    _root_.guard (kw == letters "const" && id == letters name && sym == letters "Symbol")
    return (raw, rest)
  | _ => none

private def literal (raw : List Nat) : Option Int := do
  _root_.guard (raw.head?.any decimalDigit)
  return Int.ofNat (← bigint raw)

private def number : List Item → Option Int
  | [.word raw] => literal raw
  | [.punct 45, .word raw] => do return -(← literal raw)
  | _ => none

private def key (name : String) : Item → Bool
  | .word k => (name == "value" || name == "total") && k == letters name
  | .group 91 [.word k] => (name == "left" || name == "right" || name == "2") && k == letters name
  | _ => false

private def field (name : String) : List Item → Option Int
  | id :: .punct 61 :: rhs => do
    _root_.guard (key name id)
    number rhs
  | _ => none

private structure Packet where
  leftFirst : Bool
  left : Int
  right : Int
  initial : Int
  index : Int

private def packet (items : List Item) : Option Packet := do
  let [a, named, b, indexed, []] := items.splitOnP (Item.atCode 59) | none
  let initial ← field "value" named
  let index ← field "2" indexed
  if let some left := field "left" a then
    return ⟨true, left, ← field "right" b, initial, index⟩
  return ⟨false, ← field "left" b, ← field "right" a, initial, index⟩

private def setter (typed : Bool) (name : String) : List Item → Option (Int × List Item)
  | .word kw :: id :: .group 40 args :: .group 123 code :: rest => do
    _root_.guard (kw == letters "set" && key name id &&
      Post.parameter typed (letters "v") "bigint" args)
    let [.word dst, .punct 46, .word field, .punct 61, .word src, .punct 46, .word other,
        .punct 42, .word factor, .punct 43, .word v, .punct 59] := code | none
    _root_.guard (dst == letters "this" && src == dst && field == letters "total" &&
      other == field && v == letters "v")
    return (← literal factor, rest)
  | _ => none

private def sink (typed : Bool) (items : List Item) : Option (Int × Int) := do
  let (start, .punct 59 :: rest) := items.span (fun t => !t.atCode 59) | none
  let (a, rest) ← setter typed "left" rest
  let (b, rest) ← setter typed "right" rest
  let (c, rest) ← setter typed "value" rest
  let (d, []) ← setter typed "2" rest | none
  _root_.guard (a == b && b == c && c == d)
  return (← field "total" start, a)

private def mutation : List Item → Option Change
  | .word src :: .group 91 [.word field] :: .punct 43 :: .punct 61 :: amount => do
    _root_.guard (src == letters "source" && field == letters "left")
    return .bump (← number amount)
  | [.word obj, .punct 46, .word fn, .group 40 [.word src, .punct 44, .word field,
      .punct 44, .group 123 [.word attr, .punct 58, .word flag]]] => do
    _root_.guard (obj == letters "Object" && fn == letters "defineProperty" &&
      src == letters "source" && field == letters "left" &&
      attr == letters "enumerable" && flag == letters "false")
    return .hide
  | _ => none

private def descriptor (input : Ident) (raw : List Item) : Option (Bool × Change) := do
  let [.word obj, .punct 46, .word fn, .group 40 [.word src, .punct 44, .quoted name,
      .punct 44, .group 123 [.word attr, .punct 58, .word flag, .punct 44,
        .word method, .group 40 [], .group 123 body]]] := raw | none
  _root_.guard (obj == letters "Object" && fn == letters "defineProperty" &&
    src == letters "source" && name == letters "value" && attr == letters "enumerable" &&
    (flag == letters "true" || flag == letters "false") && method == letters "get")
  let [change, [.word ret, .word id], []] := body.splitOnP (Item.atCode 59) | none
  _root_.guard (ret == letters "return" && id == input)
  return (flag == letters "true", ← mutation change)

private def fresh : List Item → Bool
  | [.word kw, .word id, .punct 61, .word alloc, .word ctor, .group 40 []] =>
    kw == letters "const" && id == letters "source" &&
    alloc == letters "new" && ctor == letters "Packet"
  | _ => false

private def assigned : List Item → Bool
  | [.word kw, .word id, .punct 61, .word obj, .punct 46, .word fn, .group 40
      [.word alloc, .word ctor, .group 40 [], .punct 44, .word src]] =>
    kw == letters "const" && id == letters "target" && obj == letters "Object" &&
    fn == letters "assign" && alloc == letters "new" && ctor == letters "Sink" &&
    src == letters "source"
  | _ => false

private def spread : List Item → Bool
  | [.word kw, .word id, .punct 61, .group 123 [.punct 46, .punct 46, .punct 46, .word src]] =>
    kw == letters "const" && id == letters "copy" && src == letters "source"
  | _ => false

private def answer : List Item → Bool
  | [.word ret, .word dst, .punct 46, .word id, .punct 43,
      .group 40 [.word first, .group 91 [.word left], .punct 63, .punct 63, .word zero],
      .punct 43, .word second, .group 91 [.word right]] =>
    ret == letters "return" && dst == letters "target" && id == letters "total" &&
    first == letters "copy" && second == first && left == letters "left" &&
    right == letters "right" && zero == letters "0n"
  | _ => false

private def signature (typed : Bool) (input : Ident) (args : List Item) : Option Bool := do
  let first :: result :: rest := args.splitOnP (Item.atCode 44) | none
  _root_.guard (Post.parameter typed input "bigint" first &&
    Post.parameter typed (letters "result") "bigint" result)
  if rest.isEmpty then return false
  let [total, left, right, calls] := rest | none
  _root_.guard (Post.parameter typed (letters "total") "bigint" total &&
    Post.parameter typed (letters "copiedRight") "bigint" right &&
    Post.parameter typed (letters "calls") "string" calls)
  match typed, left with
  | true, [.word id, .punct 58, .word big, .punct 124, .word u] =>
    _root_.guard (id == letters "copiedLeft" && big == letters "bigint" && u == letters "undefined")
  | false, [.word id] => _root_.guard (id == letters "copiedLeft")
  | _, _ => none
  return true

private def slot (extended : Bool) (id : Ident) : Option Slot := do
  if id == letters "result" then return .result
  _root_.guard extended
  if id == letters "total" then return .total
  if id == letters "copiedLeft" then return .left
  if id == letters "copiedRight" then return .right
  none

private def clauses (extended : Bool) (input : Ident) : Scalar.Expr → Option (List Clause)
  | .grouped e => clauses extended input e
  | .binary .andOp l r => do return (← clauses extended input l) ++ (← clauses extended input r)
  | .binary op l r => do
    let .var id := l.ungroup | none
    if extended && id == letters "calls" then
      let .str raw := r.ungroup | none
      _root_.guard (op == .eq)
      return [.calls (String.ofList (raw.map (fun unit => Char.ofNat unit.toNat)))]
    let field ← slot extended id
    if let .var u := r.ungroup then
      if field == .left && u == letters "undefined" then
        _root_.guard (op == .eq || op == .ne)
        return [.missing (op == .eq)]
    _root_.guard (op == .eq)
    return [.equal field (← Locals.Reader.arithmetic { input := some input } r)]
  | _ => none

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (clean text)
  let tokens ← lex text
  _root_.guard (tokens.all token)
  let (left, rest) ← symbol "left" (← group [] [] tokens)
  let (right, rest) ← symbol "right" rest
  let .word classWord :: .word first :: .group 123 sourceFields ::
      .word next :: .word second :: .group 123 targetFields ::
      .word pub :: .word fn :: .word name :: .group 40 params :: more := rest | none
  let input ← Locals.Reader.parameter typed params
  _root_.guard (classWord == letters "class" && next == classWord && first == letters "Packet" &&
    second == letters "Sink" && pub == letters "export" && fn == letters "function" &&
    valid name && valid input)
  let data ← packet sourceFields
  let (start, factor) ← sink typed targetFields
  let .group 123 code :: .word keyword :: .word predName :: .group 40 args :: after ←
    Locals.Reader.annotation typed "bigint" more | none
  let [init, define, assign, copy, last, []] := code.splitOnP (Item.atCode 59) | none
  _root_.guard (fresh init && assigned assign && spread copy && answer last && keyword == fn &&
    predName == name ++ letters "_ensures")
  let (visible, change) ← descriptor input define
  let extended ← signature typed input args
  let [.group 123 (.word ret :: expr)] ← Locals.Reader.annotation typed "boolean" after | none
  _root_.guard (ret == letters "return")
  let (e, [.punct 59]) ← Scalar.parse text.length 1 expr | none
  let p : Program := ⟨data.leftFirst, data.left, data.right, data.initial, data.index,
    start, factor, visible, change⟩
  return ⟨left, right, name, input, p, extended, ← clauses extended input e⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def check (ts js : List Nat) := (readPair ts js).any File.verify

def runFile (reading : Option File) (name : Ident) (x : Int) : Action Val :=
  match reading with
  | some f => if name = f.name then f.program.invoke x else unsupported
  | none => unsupported

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ s, Locals.Realm s → ∀ x, ∃ out,
    runFile (readTS ts) f.name x s = some out ∧
    runFile (readJS js) f.name x s = some out ∧
    Locals.Frame s out.heap ∧ extract x out = some (f.program.snapshot x) ∧
    f.holds (f.program.observe x) = true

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) :
    runFile (readTS ts) name x = runFile (readJS js) name x := by
  rw [pair.1, pair.2]

theorem Corresponds.private_name (pair : Corresponds ts js f) {name : Ident}
    (hidden : name ≠ f.name) (x : Int) :
    runFile (readTS ts) name x = unsupported ∧ runFile (readJS js) name x = unsupported := by
  simp [runFile, pair.1, pair.2, hidden]

theorem Corresponds.executed (pair : Corresponds ts js f) (s : Heap) (ok : Locals.Realm s)
    (x : Int) : ∃ out,
    runFile (readTS ts) f.name x s = some out ∧
    runFile (readJS js) f.name x s = some out ∧
    Locals.Frame s out.heap ∧ extract x out = some (f.program.snapshot x) := by
  obtain ⟨out, ran, observed⟩ := f.program.executed x s ok
  refine ⟨out, ?_, ?_, f.program.frame x s ok ran, observed⟩ <;>
    simp [runFile, pair.1, pair.2, ran]

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js := by
  refine ⟨f, pair, fun s ok x => ?_⟩
  obtain ⟨out, src, dst, frame, observed⟩ := pair.executed s ok x
  exact ⟨out, src, dst, frame, observed, f.verify_iff.mp verified x⟩

private def fresh : Heap := fun _ => {}

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  ∃ out, runFile (readTS ts) f.name o.input fresh = some out ∧
    runFile (readJS js) f.name o.input fresh = some out ∧
    (extract o.input out).map Snapshot.observed = some o ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨out, src, dst, _, got⟩ := pair.executed fresh rfl o.input
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  refine ⟨out, src, dst, ?_, failed⟩
  rw [got]
  exact congrArg some eq.symm

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  obtain ⟨_, _, _, _, _, yes⟩ := all fresh rfl o.input
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, all⟩
    have verified := file.verify_iff.mpr fun x => by
      obtain ⟨_, _, _, _, _, yes⟩ := all fresh rfl x
      exact yes
    simp [check, readPair_iff.mpr pair, verified]

end ECMA.Objects.Computed
