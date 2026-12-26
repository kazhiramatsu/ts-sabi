import ObjectCollectionsContract

/- One exported collection operation, optionally followed by its
   non-exported _ensures. The JS reader uses the actual expression,
   not type annotations, to choose the operation and output form.
   Builtins, Object.prototype and Array.prototype are pristine. -/
namespace ECMA.Objects.Collections
open Source

structure File where
  name : Ident
  target : Ident
  op : Op
  contract : Option Contract
  deriving DecidableEq

namespace Reader

private def binding (name : Ident) : Bool :=
  Effect.Reader.binding name && name != letters "Object" && name != letters "Reflect"

private def bag : List Item → Option (List Item)
  | .word decl :: .word name :: .group 123
      [.group 91 [.word key, .punct 58, .word str, .punct 124, .word sym],
        .punct 58, .word value, .punct 59] :: rest => do
    _root_.guard (decl == letters "interface" && name == letters "Bag" && binding key &&
      str == letters "string" && sym == letters "symbol" && value == letters "bigint")
    return rest
  | _ => none

private def parameter (typed : Bool) (args : List Item) : Option (Ident × List Item) := do
  let .word name :: rest := args | none
  _root_.guard (binding name)
  if !typed then return (name, rest)
  let .punct 58 :: .word ty :: tail := rest | none
  _root_.guard (ty == letters "Bag")
  return (name, tail)

private def annotation (typed : Bool) (op : Op) (tokens : List Item) : Bool :=
  if !typed then tokens.isEmpty else
  match op, tokens with
  | .keys, [.punct 58, .word item, .group 91 []]
  | .inherited, [.punct 58, .word item, .group 91 []] => item == letters "string"
  | .values, [.punct 58, .word item, .group 91 []] => item == letters "bigint"
  | .entries, [.punct 58, .group 91 [.word key, .punct 44, .word value], .group 91 []] =>
      key == letters "string" && value == letters "bigint"
  | .reflect, [.punct 58, .group 40 [.word str, .punct 124, .word sym], .group 91 []] =>
      str == letters "string" && sym == letters "symbol"
  | .spread, [.punct 58, .word ty] => ty == letters "Bag"
  | _, _ => false

private def builtin (base name : Ident) : Option Op := do
  if base == letters "Reflect" && name == letters "ownKeys" then return .reflect
  _root_.guard (base == letters "Object")
  if name == letters "keys" then return .keys
  if name == letters "values" then return .values
  if name == letters "entries" then return .entries
  none

private def body (typed : Bool) (target : Ident) : List Item → Option Op
  | [.word ret, .word base, .punct 46, .word fn, .group 40 [.word obj], .punct 59] => do
    _root_.guard (ret == letters "return" && obj == target)
    builtin base fn
  | [.word ret, .group 123 [.punct 46, .punct 46, .punct 46, .word obj], .punct 59] => do
    _root_.guard (ret == letters "return" && obj == target)
    return .spread
  | .word decl :: .word acc :: rest => do
    _root_.guard (decl == letters "const" && binding acc && acc != target)
    let (ty, loop) := rest.span (fun t => !t.atCode 61)
    _root_.guard (annotation typed .inherited ty)
    let [.punct 61, .group 91 [], .punct 59, .word start,
      .group 40 [.word localDecl, .word key, .word prep, .word obj],
      .group 123 [.word receiver, .punct 46, .word push, .group 40 [.word item], .punct 59],
      .word ret, .word result, .punct 59] := loop | none
    _root_.guard (start == letters "for" && localDecl == letters "const" &&
      binding key && key != target && key != acc && prep == letters "in" && obj == target &&
      receiver == acc && push == letters "push" && item == key &&
      ret == letters "return" && result == acc)
    return .inherited
  | _ => none

private def metric (op : Op) (source result : Ident) :
    List Item → Option (Metric × List Item)
  | .word base :: .punct 46 :: .word method :: .group 40 [.word arg] ::
      .punct 46 :: .word len :: rest => do
    _root_.guard (len == letters "length")
    let call ← builtin base method
    if arg == source && call == .keys then return (.own, rest)
    if arg == source && call == .reflect then return (.all, rest)
    if arg == result && op == .spread && call == .reflect then return (.result, rest)
    none
  | .word arg :: .punct 46 :: .word len :: rest => do
    _root_.guard (arg == result && len == letters "length" && op != .spread)
    return (.result, rest)
  | .word token :: rest => do
    _root_.guard (token == letters "0")
    return (.zero, rest)
  | _ => none

private def comparison : List Item → Option (Relation × List Item)
  | .equal true true :: rest => some (.eq, rest)
  | .equal true false :: rest => some (.ne, rest)
  | .punct 60 :: .punct 61 :: rest => some (.le, rest)
  | .punct 62 :: .punct 61 :: rest => some (.ge, rest)
  | .punct 60 :: rest => some (.lt, rest)
  | .punct 62 :: rest => some (.gt, rest)
  | _ => none

private def atom (op : Op) (source result : Ident) (items : List Item) :
    Option (Atom × List Item) := do
  let (a, more) ← metric op source result items
  let (rel, rhs) ← comparison more
  let (b, rest) ← metric op source result rhs
  return (⟨a, rel, b⟩, rest)

private def ensures (typed : Bool) (name source : Ident) (op : Op) (raw : List Item) :
    Option Contract := do
  let .word fn :: .word predicate :: .group 40 args :: remaining := raw | none
  _root_.guard (fn == letters "function" && predicate == name ++ letters "_ensures")
  let (obj, .punct 44 :: .word result :: ann) ← parameter typed args | none
  _root_.guard (obj == source && binding result && result != source && annotation typed op ann)
  let terms ← match typed, remaining with
    | true, [.punct 58, .word ty, .group 123 body] => do
      _root_.guard (ty == letters "boolean")
      some body
    | false, [.group 123 body] => some body
    | _, _ => none
  let .word ret :: expr := terms | none
  _root_.guard (ret == letters "return")
  let parse := atom op source result
  let (first, rest) ← parse expr
  if let [.punct 59] := rest then return .test first
  let .punct 63 :: yes := rest | none
  let (a, .punct 58 :: no) ← parse yes | none
  let (b, [.punct 59]) ← parse no | none
  return .conditional first a b

-- A split ellipsis or a split <= or >= cannot be reconstructed by
-- grouping whitespace-separated punctuation.
private def contiguous : List Nat → Bool
  | [] => true
  | c :: cs =>
    !([46,60,62].contains c && cs.head?.any space &&
      (cs.dropWhile space).head? == some (if c == 46 then 46 else 61)) && contiguous cs

def read (typed : Bool) (raw : List Nat) : Option File := do
  _root_.guard (raw.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard (contiguous raw)
  let grouped ← group [] [] (← lex raw)
  let .word pub :: .word fn :: .word name :: .group 40 args :: rest ←
    if typed then bag grouped else some grouped | none
  _root_.guard (pub == letters "export" && fn == letters "function" && binding name)
  let (target, []) ← parameter typed args | none
  let (ann, .group 123 terms :: more) := rest.span (fun t => match t with
      | .group 123 _ => false
      | _ => true) | none
  let op ← body typed target terms
  _root_.guard (annotation typed op ann)
  let contract ← if more.isEmpty then some none else
    (ensures typed name target op more).map some
  return ⟨name, target, op, contract⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def File.counterexample (f : File) : Option Counts :=
  f.contract.bind (fun spec => spec.counterexample f.op)

def File.verify (f : File) := f.counterexample.isNone
def check (ts js : List Nat) := (readPair ts js).any File.verify
def File.holds (f : File) (c : Counts) := f.contract.all (fun spec => spec.eval c)

def File.invoke (f : File) (h : Hooks) (fuel : Nat) (x : Ref) : Action Output :=
  f.op.run h fuel x

def runFile (reading : Option File) (name : Ident) (h : Hooks) (fuel : Nat)
    (x : Ref) : Action Output :=
  match reading with
  | none => unsupported
  | some file => if file.name = name then file.invoke h fuel x else unsupported

-- Universal validity of the explicit length condition and the complete
-- ordered result for every admitted receiver. Array lengths are modeled
-- as natural numbers for representable arrays, excluding allocation errors.
def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ (∀ c, Counts.Valid f.op c → f.holds c = true) ∧
    ∀ s x n, Admitted f.op s x n → ∃ chain, Ordered f.op s x n chain ∧
      ∀ h fuel, n ≤ fuel →
        let value := f.op.expected (s x) chain
        let out : Finish Output := ⟨s, .ok value, f.op.events (s x) x chain⟩
        runFile (readTS ts) f.name h fuel x s = some out ∧
        runFile (readJS js) f.name h fuel x s = some out ∧
        f.holds (counts (s x) value) = true

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨a, source, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b, target, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst b
      cases rest
      exact ⟨source, target⟩
    · contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

theorem File.verify_iff (file : File) :
    file.verify = true ↔ ∀ c, Counts.Valid file.op c → file.holds c = true := by
  cases spec : file.contract with
  | none => simp [verify, counterexample, holds, spec]
  | some cond =>
    simp only [verify, counterexample, holds, spec, Option.bind_some, Option.all_some]
    exact cond.verify_iff file.op

theorem File.counterexample_correct {c : Counts} (hit : f.counterexample = some c) :
    Counts.Valid f.op c ∧ f.holds c = false := by
  cases spec : f.contract with
  | none => simp [counterexample, spec] at hit
  | some cond =>
    simp only [counterexample, spec, Option.bind_some] at hit
    simpa [holds, spec] using Contract.counterexample_valid hit

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident)
    (h : Hooks) (fuel : Nat) (x : Ref) :
    runFile (readTS ts) name h fuel x = runFile (readJS js) name h fuel x := by
  rw [pair.1, pair.2]

theorem Corresponds.correct (pair : Corresponds ts js f) (ok : f.verify = true) :
    ProgramCorrect ts js := by
  have holds := f.verify_iff.mp ok
  refine ⟨f, pair, holds, fun s x n admitted => ?_⟩
  obtain ⟨chain, order⟩ := admitted.ordered
  refine ⟨chain, order, fun h fuel enough => ?_⟩
  simp [runFile, pair.1, pair.2, File.invoke, order.correct admitted h enough, holds _ order.valid]

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, holds, _⟩
    simp [check, readPair_iff.mpr pair, file.verify_iff.mpr holds]

end ECMA.Objects.Collections
