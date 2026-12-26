import ForIn

/- An explicit Bag index signature describes the TypeScript input.
   Both texts independently specify a seed and one read per iteration.
   The source annotation does not establish descriptor attributes, order,
   or a prototype. These are properties of the admitted run-time heap. -/
namespace ECMA.Objects.ForIn
open Source

inductive Operation where
  | add | sub | mul
  | weighted (factor : Int)
  deriving DecidableEq

def Operation.apply : Operation → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .weighted n => fun a v => a * n + v

structure File where
  name : Ident
  object : Ident
  accumulator : Ident
  key : Ident
  seed : Int
  op : Operation
  deriving DecidableEq

namespace Reader

private def bag : List Item → Option (List Item)
  | .word decl :: .word name :: .group 123
      [.word ro, .group 91 [.word id, .punct 58, .word str],
        .punct 58, .word value, .punct 59] :: rest => do
    _root_.guard (decl == letters "interface" && name == letters "Bag" &&
      ro == letters "readonly" && Effect.Reader.binding id &&
      str == letters "string" && value == letters "bigint")
    return rest
  | _ => none

private def parameter (typed : Bool) : List Item → Option Ident
  | .word name :: rest => do
    _root_.guard (Effect.Reader.binding name)
    if typed then
      let [.punct 58, .word kind] := rest | none
      _root_.guard (kind == letters "Bag")
    else _root_.guard rest.isEmpty
    return name
  | _ => none

private def annotation (typed : Bool) (items : List Item) : Option (List Item) := do
  if !typed then return items
  let .punct 58 :: .word b :: rest := items | none
  _root_.guard (b == letters "bigint")
  return rest

private def decimal (word : List Nat) : Option Int := do
  _root_.guard (word.head?.any decimalDigit && word.dropLast.all decimalDigit &&
    (word.head? != some 48 || word == letters "0n"))
  return Int.ofNat (← bigint word)

private def literal : List Item → Option (Int × List Item)
  | .word token :: rest => do return (← decimal token, rest)
  | .punct 45 :: .word token :: rest => do return (-(← decimal token), rest)
  | _ => none

private def operation (obj acc key : Ident) (raw : List Item) : Option Operation := do
  let .word target :: rhs := raw | none
  _root_.guard (target == acc)
  if let [.punct op, .punct 61, .word src, .group 91 [.word index], .punct 59] := rhs then
    _root_.guard (src == obj && index == key)
    match op with
    | 43 => return .add
    | 45 => return .sub
    | 42 => return .mul
    | _ => none
  let .punct 61 :: .word prior :: .punct 42 :: tail := rhs | none
  let (factor, [.punct 43, .word src, .group 91 [.word index], .punct 59]) ← literal tail | none
  _root_.guard (prior == acc && src == obj && index == key)
  return .weighted factor

private def contiguous : List Nat → Bool
  | [] => true
  | c :: cs =>
    !([42,43,45].contains c && cs.head?.any space &&
      (cs.dropWhile space).head? == some 61) && contiguous cs

def read (typed : Bool) (raw : List Nat) : Option File := do
  _root_.guard (raw.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard (contiguous raw)
  let grouped ← group [] [] (← lex raw)
  let .word pub :: .word fn :: .word name :: .group 40 args :: rest ←
    if typed then bag grouped else some grouped | none
  _root_.guard (pub == letters "export" && fn == letters "function" && Effect.Reader.binding name)
  let obj ← parameter typed args
  let [.group 123 (.word decl :: .word acc :: init)] ← annotation typed rest | none
  _root_.guard (decl == letters "let" && Effect.Reader.binding acc && obj != acc)
  let .punct 61 :: expr ←
    if init.head?.any (Item.atCode 58) then annotation typed init else some init | none
  let (seed, [.punct 59, .word loop, .group 40 [.word binding, .word key, .word prep, .word src],
      .group 123 body, .word ret, .word output, .punct 59]) ← literal expr | none
  _root_.guard (loop == letters "for" && binding == letters "const" &&
    Effect.Reader.binding key && key != obj && key != acc && prep == letters "in" &&
    src == obj && ret == letters "return" && output == acc)
  return ⟨name, obj, acc, key, seed, ← operation obj acc key body⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def File.invoke (f : File) (h : Hooks) (fuel : Nat) (x : Ref) : Action Val := fun s => do
  let keys ← enumerate s fuel (some x) []
  foldKeys h fuel x f.op.apply f.seed keys s

def runFile (reading : Option File) (name : Ident) (h : Hooks) (fuel : Nat)
    (x : Ref) : Action Val :=
  match reading with
  | none => unsupported
  | some file => if file.name = name then file.invoke h fuel x else unsupported

-- The result is specified using declarative property order and the first
-- descriptor found along each prototype chain, independently of hooks and
-- of the traversal budget. There is no fixed limit on the chain length.
def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ s x n, Admitted s x n →
    ∃ keys values, Order s (some x) n keys ∧ keys.Nodup ∧ Values s x n keys values ∧
      ∀ h fuel, n ≤ fuel →
        let expected := outcome s x keys (values.foldl f.op.apply f.seed)
        runFile (readTS ts) f.name h fuel x s = some expected ∧
        runFile (readJS js) f.name h fuel x s = some expected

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

theorem File.correct {s : Heap} {x : Ref} {n : Nat} {keys : List Key} {values : List Int}
    (file : File) (order : Order s (some x) n keys) (readings : Values s x n keys values)
    (h : Hooks) (fuel : Nat) (enough : n ≤ fuel) :
    file.invoke h fuel x s = some (outcome s x keys (values.foldl file.op.apply file.seed)) := by
  unfold invoke
  rw [order.collected enough]
  exact readings.fold h enough _ _

theorem File.unchanged {s : Heap} {x : Ref} {n fuel : Nat} {out : Finish Val} {h : Hooks}
    (file : File) (ok : Admitted s x n) (enough : n ≤ fuel)
    (ran : file.invoke h fuel x s = some out) : out.heap = s := by
  obtain ⟨_, order⟩ := ordered ok.1
  obtain ⟨_, readings⟩ := order.values ok.2
  rw [file.correct order readings h fuel enough] at ran
  cases ran
  rfl

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident)
    (h : Hooks) (fuel : Nat) (x : Ref) :
    runFile (readTS ts) name h fuel x = runFile (readJS js) name h fuel x := by
  rw [pair.1, pair.2]

theorem Corresponds.correct (pair : Corresponds ts js f) : ProgramCorrect ts js := by
  refine ⟨f, pair, fun s x n ok => ?_⟩
  obtain ⟨keys, order⟩ := ordered ok.1
  obtain ⟨values, readings⟩ := order.values ok.2
  refine ⟨keys, values, order, order.nodup, readings, fun h fuel enough => ?_⟩
  simp [runFile, pair.1, pair.2, f.correct order readings h fuel enough]

theorem program_iff : (readPair ts js).isSome = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp ok
    exact (readPair_iff.mp found).correct
  · rintro ⟨_, pair, _⟩
    exact Option.isSome_iff_exists.mpr ⟨_, readPair_iff.mpr pair⟩

end ECMA.Objects.ForIn
