import PromiseRaceLaws

/- Shared entry for direct combinators and a Promise.race whose result
   is followed by a nonempty then/catch/finally chain. The output must
   mention the same handlers in the same order. The existing direct
   reader still accepts exactly the single-semicolon return suffix. -/
namespace ECMA.Promises.Deferred.Entry
open _root_.Source

abbrev Answer := Deferred.Answer
abbrev Reply := Deferred.Reply

structure File where
  body : Deferred.File
  stages : List PromiseChains.Stage
  deriving DecidableEq

def File.name (f : File) := f.body.name

def chain (typed : Bool) (text : List Nat) (f : Deferred.File) (items : List Item) :
    Option File := do
  _root_.guard (f.method == .race && (text.splitOnP lineEnd).all PromiseChains.Reader.safeLine)
  let first :: rest ← PromiseChains.Reader.links typed text.length f.param items | none
  return ⟨f,first :: rest⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let (f,suffix) ← Deferred.Reader.readParts typed text
  match suffix with
  | [.punct 59] => return ⟨f,[]⟩
  | _ => chain typed text f suffix

def readTS := read true
def readJS := read false

def Corresponds (ts js : List Nat) (f : File) : Prop :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

private theorem chained {typed : Bool} {text : List Nat} {f : Deferred.File}
    {suffix : List Item} {out : File} (found : chain typed text f suffix = some out) :
    out.body.method = .race ∧ out.stages ≠ [] := by
  obtain ⟨_,valid,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨stages,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases stages with
  | nil => cases rest
  | cons stage tail =>
    cases rest
    simp [_root_.guard] at valid
    exact ⟨valid.1,by simp⟩

theorem direct_iff {typed : Bool} {text : List Nat} {f : Deferred.File} :
    read typed text = some ⟨f,[]⟩ ↔ Deferred.Reader.read typed text = some f := by
  simp only [read,Deferred.Reader.read,bind,Option.bind]
  cases Deferred.Reader.readParts typed text with
  | none => simp
  | some pair =>
    obtain ⟨g,suffix⟩ := pair
    simp only
    split
    · simp
    · have fail : chain typed text g suffix ≠ some ⟨f,[]⟩ := fun h => (chained h).2 rfl
      simp [fail]
      split <;> simp_all

theorem race_only {typed : Bool} {text : List Nat} {f : File} (found : read typed text = some f)
    (nonempty : f.stages ≠ []) : f.body.method = .race := by
  obtain ⟨⟨g,suffix⟩,_,rest⟩ := Option.bind_eq_some_iff.mp found
  dsimp only at rest
  split at rest
  · cases rest
    contradiction
  · exact (chained rest).1

theorem readPair_iff {ts js : List Nat} {f : File} :
    readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro found
    obtain ⟨a,source,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨b,target,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst b
      cases rest
      exact ⟨source,target⟩
    · contradiction
  · intro same
    simp [readPair,same.1,same.2]

theorem direct_pair {ts js : List Nat} {f : Deferred.File} :
    readPair ts js = some ⟨f,[]⟩ ↔ Deferred.readPair ts js = some f := by
  rw [readPair_iff,Deferred.readPair_iff]
  exact and_congr direct_iff direct_iff

def File.output (f : File) (x : Int) : Answer :=
  match f.stages with
  | [] => f.body.output x
  | stages => PromiseRace.predicted (environment f.body.param x) (f.body.commands x) stages

def File.required (f : File) (x : Int) := f.body.required x

def File.judge (f : File) (x : Int) := decide (f.output x = f.required x)

def File.perform (f : File) (x : Int) : Option Answer := do
  match f.stages with
  | [] =>
    let (answer,_,_) ← mixedCheckpoint f.body.method (f.body.early x) (f.body.late x) (f.body.jobs x)
    return answer
  | stages =>
    let r ← PromiseRace.run (environment f.body.param x) (f.body.early x) (f.body.late x) stages
    PromiseRace.observe stages r.final.world

def runFile (reading : Option File) (name : Ident) (x : Int) : Option Answer := do
  let f ← reading
  _root_.guard (f.name == name)
  f.perform x

theorem File.performs (f : File) (x : Int) : f.perform x = some (f.output x) := by
  unfold File.perform File.output
  cases f.stages with
  | nil =>
    have done := mixed_observation f.body.method (f.body.early x) (f.body.late x)
    simp only [Deferred.File.jobs,Deferred.File.commands,done]
    rfl
  | cons stage tail =>
    obtain ⟨r,ran,seen⟩ := PromiseRace.total (environment f.body.param x)
      (f.body.early x) (f.body.late x) (stage :: tail)
    simp only [ran,bind,Option.bind,PromiseRace.predicted_eq]
    exact seen.terminal

end ECMA.Promises.Deferred.Entry
