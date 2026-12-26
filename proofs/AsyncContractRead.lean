import AsyncContractRun
import EffectContract

/- An async bigint procedure, a required _ensures and an optional
   _rejects. Each predicate is a separate ordinary boolean function
   receiving all original arguments in order, then the actual returned
   bigint or thrown bigint. When _rejects is absent, every rejection is
   a violation. Parameters are positional, distinct and explicitly typed.
   No implicit, missing, extra, default or rest arguments are modeled. -/
namespace ECMA.AsyncFunctions.Contracts
open Objects Source

structure Assertion where
  names : List Ident
  test : Condition
  deriving DecidableEq

structure File where
  name : Ident
  params : List Ident
  code : Code
  post : Assertion
  onReject : Option Assertion
  deriving DecidableEq

def Assertion.Valid (a : Assertion) (arity : Nat) : Prop :=
  a.names.Nodup ∧ a.names.length = arity+1 ∧ a.test.names ⊆ a.names

instance (a : Assertion) (n : Nat) : Decidable (a.Valid n) := by
  unfold Assertion.Valid
  infer_instance

def File.Valid (f : File) : Prop :=
  f.params.Nodup ∧ f.post.Valid f.params.length ∧
    ∀ a ∈ f.onReject.toList, a.Valid f.params.length

instance (f : File) : Decidable f.Valid := by
  unfold File.Valid
  infer_instance

namespace Reader

private def params (typed : Bool) (items : List Item) : Option (List Ident) :=
  if items.isEmpty then some []
  else (items.splitOnP (Item.atCode 44)).mapM (AsyncFunctions.Reader.parameter typed)

private def assertion (typed : Bool) (fuel : Nat) (expected : Ident) (items : List Item) :
    Option (Assertion × List Item) := do
  let .word func :: .word name :: .group 40 raw :: rest := items | none
  _root_.guard (func == letters "function" && name == expected)
  let names ← params typed raw
  let .group 123 (.word ret :: values) :: tail ← AsyncFunctions.Reader.annotation typed false rest
    | none
  _root_.guard (ret == letters "return")
  let (e,[.punct 59]) ← Scalar.parse fuel 1 values | none
  let test ← AsyncFunctions.Reader.condition names e
  return (⟨names,test⟩,tail)

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard (AsyncFunctions.Reader.contiguous text &&
    (text.splitOnP lineEnd).all AsyncFunctions.Reader.safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word modifier :: .word fn :: .word name :: .group 40 raw :: rest ←
    group [] [] tokens | none
  _root_.guard (pub == letters "export" && modifier == letters "async" &&
    fn == letters "function" && Effect.Reader.binding name && !Effect.specName name &&
    !(letters "_rejects").isSuffixOf name)
  let labels ← params typed raw
  let .group 123 main :: rest ← AsyncFunctions.Reader.annotation typed true rest | none
  let code ← AsyncFunctions.Reader.block typed (text.length + 1) labels main
  let (post,rest) ← assertion typed text.length (name ++ Effect.ensures) rest
  let onReject ← if rest.isEmpty then some none else do
    let (fail,[]) ← assertion typed text.length (name ++ letters "_rejects") rest | none
    some (some fail)
  return ⟨name,labels,code,post,onReject⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if f.Valid then some f else none

theorem closed {typed : Bool} {text : List Nat} {f : File} (h : read typed text = some f) :
    f.Valid := by
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp h
  split at later
  · cases later; assumption
  · contradiction

end Reader

def readTS := Reader.read true
def readJS := Reader.read false
def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

theorem readPair_iff {ts js : List Nat} {f : File} :
    readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨a,source,rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b,target,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst b
      cases rest
      exact ⟨source,target⟩
    · contradiction
  · intro pair
    simp [readPair,pair.1,pair.2]

def File.locals (f : File) (xs : List Int) := Effect.fromSnapshot f.params xs

def File.output (f : File) (xs : List Int) := f.code.eval (f.locals xs)

def Assertion.args (a : Assertion) (xs : List Int) (y : Int) :=
  Effect.fromSnapshot a.names (xs ++ [y])

def Assertion.eval (a : Assertion) (xs : List Int) (y : Int) :=
  a.test.eval (a.args xs y)

def File.judge (f : File) (xs : List Int) : Bool :=
  match f.output xs with
  | .normal => false
  | .returned n => f.post.eval xs n
  | .raised n => f.onReject.any fun a => a.eval xs n

def check (ts js : List Nat) (xs : List Int) : Option Bool := do
  let f ← readPair ts js
  _root_.guard (f.params.length == xs.length)
  return f.judge xs

def terminal (ts js : List Nat) (xs : List Int) : Option Exit := do
  let f ← readPair ts js
  _root_.guard (f.params.length == xs.length)
  return f.output xs

def runFile (reading : Option File) (name : Ident) (xs : List Int) (host : Promises.Host)
    (n : Nat) : Option (Ref × AsyncFunctions.State) := do
  let f ← reading
  _root_.guard (f.name == name && f.params.length == xs.length)
  run host (f.code.lower (f.locals xs)) n {}

-- A fixed signature reduces to one ordinary universal quantifier per
-- argument, while the public correctness claim ranges over whole lists.
def Inputs : Nat → (List Int → Prop) → Prop
  | 0,k => k []
  | n+1,k => ∀ x : Int, Inputs n (fun xs => k (x :: xs))

theorem inputs_iff {n : Nat} {k : List Int → Prop} :
    Inputs n k ↔ ∀ xs, n = xs.length → k xs := by
  induction n generalizing k with
  | zero =>
    constructor
    · intro h xs len
      cases xs with
      | nil => exact h
      | cons => contradiction
    · intro h; exact h [] rfl
  | succ n ih =>
    constructor
    · intro h xs len
      cases xs with
      | nil => contradiction
      | cons x xs => exact ih.mp (h x) xs (Nat.succ.inj len)
    · intro h
      rw [Inputs]
      intro x
      exact ih.mpr fun xs len => h (x :: xs) (congrArg Nat.succ len)

theorem snapshot_exact {labels : List Ident} {xs : List Int} (unique : labels.Nodup)
    (arity : labels.length = xs.length) :
    Effect.snapshot labels (Effect.fromSnapshot labels xs) = xs := by
  induction labels generalizing xs with
  | nil => cases xs <;> first | contradiction | rfl
  | cons label names ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
      have tail := ih distinct (Nat.succ.inj arity)
      rw [Effect.snapshot,List.map_cons]
      congr 1
      · simp [Effect.fromSnapshot]
      · refine Eq.trans ?_ tail
        apply List.map_congr_left
        intro n mem
        have ne : n ≠ label := fun eq => fresh (eq ▸ mem)
        simp [Effect.fromSnapshot,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]

end ECMA.AsyncFunctions.Contracts
