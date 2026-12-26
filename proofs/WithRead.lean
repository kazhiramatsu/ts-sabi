import WithScript

/- A closed, classic Script. Read the whole file and the actual dynamic
   name in the with statement. Neither module wrapping nor strict mode
   is allowed. The key "value" is shared with the ordinary object model. -/
namespace ECMA.Objects.WithEnv
open Source

namespace Reader
open Locals.Reader (items scalar arithmetic term)

private def entry (v : List Nat) : Bool :=
  Effect.Reader.binding v && v != letters "Symbol"

private def slot (fuel : Nat) (x : Ident) : List Item → Option Formula
  | .word name :: .punct 58 :: rhs => do
    _root_.guard (name == letters "value")
    term fuel (some x) rhs
  | _ => none

private def nullProto : List Item → Bool
  | [.word proto,.punct 58,.word value] => proto == letters "__proto__" && value == letters "null"
  | _ => false

private def parent (fuel : Nat) (x : Ident) (raw : List Item) : Option (Option Formula) := do
  if nullProto raw then return none
  let [.word proto,.punct 58,.group 123 fields] := raw | none
  let [base,field] := fields.splitOnP (Item.atCode 44) | none
  _root_.guard (proto == letters "__proto__" && nullProto base)
  return some (← slot fuel x field)

private def mask (raw : List Item) : Option Bool := do
  let [.group 91 [.word sym,.punct 46,.word attr],.punct 58,.group 123 inner] := raw | none
  let [base,[.word prop,.punct 58,.word flag]] := inner.splitOnP (Item.atCode 44) | none
  _root_.guard (sym == letters "Symbol" && attr == letters "unscopables" &&
    nullProto base && prop == letters "value" && (flag == letters "true" || flag == letters "false"))
  return flag == letters "true"

private def fields (fuel : Nat) (x : Ident) (raw : List Item) :
    Option (Option Formula × Option Formula × Option Bool) := do
  let first :: parts := raw.splitOnP (Item.atCode 44) | none
  let proto ← parent fuel x first
  match parts with
  | [] => return (none,proto,none)
  | [part] =>
    if let some flag := mask part then return (none,proto,some flag)
    return (some (← slot fuel x part),proto,none)
  | [own,flags] => return (some (← slot fuel x own),proto,some (← mask flags))
  | _ => none

private def assign (fuel : Nat) (raw : List Item) : Option Formula := do
  let .word name :: .punct 61 :: rhs := raw | none
  _root_.guard (name == letters "value")
  term fuel (some name) rhs

private def script (fuel : Nat) (name x : Ident) (raw : List Item) (wanted : Formula) : Option File := do
  let [.word letKw :: .word value :: .punct 61 :: initial,
       [.word constKw,.word box,.punct 61,.group 123 obj],
       .word withKw :: .group 40 [.word env] :: .group 123 body :: .word ret :: out,[]] :=
       raw.splitOnP (Item.atCode 59) | none
  _root_.guard (letKw == letters "let" && value == letters "value" && constKw == letters "const" &&
    entry box && box != value && box != x && value != x && withKw == letters "with" &&
    env == box && ret == letters "return")
  let start ← term fuel (some x) initial
  let (own,proto,blocked) ← fields fuel x obj
  let writes := body.splitOnP (Item.atCode 59)
  _root_.guard (writes.length > 1 && writes.getLast?.any List.isEmpty)
  let changes ← writes.dropLast.mapM (assign fuel)
  let result ← arithmetic {input := some value, target := some box} (← scalar fuel out)
  return ⟨name,start,own,proto,blocked,changes,result,wanted⟩

def read (text : List Nat) : Option File := do
  let [.word kw,.word name,.group 40 [.word x],.group 123 body,
       .word fn,.word spec,.group 40 [.word y,.punct 44,.word result],
       .group 123 (.word ret :: .word lhs :: .equal true true :: rest)] ← items text | none
  _root_.guard (kw == letters "function" && fn == kw && entry name && entry x &&
    spec == name ++ letters "_ensures" && entry y && y != result &&
    lhs == result && result == letters "result" && ret == letters "return")
  let [rhs,[]] := rest.splitOnP (Item.atCode 59) | none
  script text.length name x body (← term text.length (some y) rhs)

end Reader

def readScript (text : List Nat) := (Reader.read text).filter File.ready
def Corresponds (text : List Nat) (f : File) := Reader.read text = some f ∧ f.ready = true

variable {text : List Nat} {f : File}

theorem readScript_iff : readScript text = some f ↔ Corresponds text f := by
  simp [readScript,Corresponds,Option.filter_eq_some_iff]

structure Witness where
  name : Ident
  inputs : List Int
  returned : Int
  wanted : Int
  deriving DecidableEq, Repr

def File.names (f : File) := [f.name]
def File.observation (f : File) (x : Int) : Witness := ⟨f.name,[x],f.answer x,f.wanted x⟩
def File.failure (f : File) : Option Witness :=
  if f.answer 0 = f.wanted 0 then
    if f.answer 1 = f.wanted 1 then none else some (f.observation 1)
  else some (f.observation 0)
def File.verdicts (f : File) := [f.failure]

-- Every invocation runs with the same reserved private locations. The
-- theorem includes the completion, write log and the unchanged outer heap.
def File.Correct (f : File) : Prop :=
  ∀ x h, f.invoke x h = some (f.outcome x h) ∧
    (∀ i, i < 2 ∨ 4 < i → (f.outcome x h).heap i = h i) ∧
    f.answer x = f.wanted x

def ProgramCorrect (text : List Nat) := ∃ f, Corresponds text f ∧ f.Correct

def CorrectAt (text : List Nat) (f : File) (i : Nat) :=
  Corresponds text f ∧ i = 0 ∧ f.Correct

def CounterexampleAt (text : List Nat) (f : File) (i : Nat) (w : Witness) :=
  Corresponds text f ∧ i = 0 ∧ ∃ x, w = f.observation x ∧
    (∀ h, f.invoke x h = some (f.outcome x h)) ∧ f.answer x ≠ f.wanted x

theorem File.pass (ok : f.failure = none) (x : Int) : f.answer x = f.wanted x := by
  unfold failure at ok
  split at ok
  · rename_i zero
    split at ok
    · rename_i one
      exact f.exact zero one x
    contradiction
  contradiction

theorem Corresponds.correctAt (h : Corresponds text f) {i : Nat}
    (ok : f.verdicts[i]? = some none) : CorrectAt text f i := by
  cases i with
  | succ i => simp [File.verdicts] at ok
  | zero =>
    simp [File.verdicts] at ok
    exact ⟨h,rfl,fun x s => ⟨f.executed h.2 x s,fun i => (f.final x).frame s i,File.pass ok x⟩⟩

variable {i : Nat} {w : Witness}

theorem Corresponds.exposesAt (h : Corresponds text f)
    (bad : f.verdicts[i]? = some (some w)) : CounterexampleAt text f i w := by
  cases i with
  | succ i => simp [File.verdicts] at bad
  | zero =>
    simp [File.verdicts,File.failure] at bad
    split at bad
    · split at bad
      · contradiction
      rename_i wrong
      exact ⟨h,rfl,1,(Option.some.inj bad).symm,f.executed h.2 1,wrong⟩
    rename_i wrong
    exact ⟨h,rfl,0,(Option.some.inj bad).symm,f.executed h.2 0,wrong⟩

theorem Corresponds.refutedAt (h : Corresponds text f)
    (bad : f.verdicts[i]? = some (some w)) : ¬ CorrectAt text f i := by
  obtain ⟨_,_,x,_,_,wrong⟩ := h.exposesAt bad
  exact fun ok => wrong (ok.2.2 x (fun _ => {})).2.2

theorem Corresponds.refutedProgram (h : Corresponds text f)
    (bad : f.verdicts[i]? = some (some w)) : ¬ ProgramCorrect text := by
  rintro ⟨g,matchG,valid⟩
  obtain rfl := Option.some.inj ((readScript_iff.mpr matchG).symm.trans (readScript_iff.mpr h))
  exact h.refutedAt bad ⟨h,(h.exposesAt bad).2.1,valid⟩

theorem Corresponds.allProved (h : Corresponds text f)
    (ok : f.verdicts.all Option.isNone = true) : ProgramCorrect text := by
  simp [File.verdicts] at ok
  have good := h.correctAt (i := 0) (by simp [File.verdicts,ok])
  exact ⟨f,h,good.2.2⟩

end ECMA.Objects.WithEnv
