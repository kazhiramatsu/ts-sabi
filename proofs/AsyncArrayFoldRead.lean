import AsyncArrayFoldRun
import EcmaArrayMethodsRead

/- A strict module with one exported async function, a seeded for-await
   loop over a dense, stable array, and a private _ensures function whose
   independent reduce uses the original input. The function can capture
   one bigint parameter. Both reducers are pure arithmetic and tests.
   Awaiting the builtin sync array iterator is the only async operation.
   The caller must keep the array and its prototype chain unchanged. -/
namespace ECMA.AsyncArrayFold
open Source

abbrev File := Arrays.Methods.File

namespace Reader

def header (array : Ident) (params : List Item) : Option Ident := do
  let [.word decl,.word item,.word of_,.word target] := params | none
  _root_.guard (decl == letters "const" && of_ == letters "of" && array == target)
  return item

def initializer (typed : Bool) : List Item → Option (List Item)
  | .punct 61 :: rest => some rest
  | .punct 58 :: .word kind :: .punct 61 :: rest => do
    _root_.guard (typed && kind == letters "bigint")
    return rest
  | _ => none

def reducer (typed : Bool) (fuel : Nat) (array : Ident) (capture : Option Ident)
    (body : List Item) : Option Arrays.Methods.Fold := do
  let .word decl :: .word acc :: rest := body | none
  let captures := capture.toList
  _root_.guard (decl == letters "let" && Arrays.Methods.Reader.binder array captures acc)
  let (seed, .punct 59 :: .word loop :: .word suspend :: .group 40 params ::
    .group 123 (.word target :: .punct 61 :: update) :: tail) ←
    Scalar.parse fuel 1 (← initializer typed rest) | none
  _root_.guard (loop == letters "for" && suspend == letters "await" && target == acc)
  let item ← header array params
  _root_.guard (item != acc && Arrays.Methods.Reader.binder array captures item)
  let (rhs, remaining) ← Scalar.parse fuel 1 update
  match remaining with
  | [] | [.punct 59] => pure ()
  | _ => none
  let .var out := (← Arrays.Methods.Reader.returned fuel tail).ungroup | none
  _root_.guard (out == acc)
  let initial ← AsyncFunctions.Reader.arithmetic captures seed
  let step ← Arrays.Methods.Reader.expression (acc :: item :: captures) rhs
  return ⟨acc,item,initial,step⟩

-- Shared by the exhaustive reducer and the short-circuiting search.
structure Parts where
  name : Ident
  array : Ident
  capture : Option Ident
  main : List Item
  postArray : Ident
  postCapture : Option Ident
  result : Ident
  expected : Scalar.Expr

def parts (typed : Bool) (text : List Nat) : Option Parts := do
  _root_.guard (AsyncFunctions.Reader.contiguous text &&
    (text.splitOnP lineEnd).all AsyncFunctions.Reader.safeLine)
  let .word pub :: .word prefix_ :: .word fn :: .word name :: .group 40 params :: after ←
    Arrays.Methods.Reader.items text | none
  _root_.guard (pub == letters "export" && prefix_ == letters "async" &&
    fn == letters "function" && Effect.Reader.binding name && !Effect.specName name)
  let (array,capture) ← Arrays.Methods.Reader.inputs typed (params.splitOnP (Item.atCode 44))
  let .group 123 main :: .word spec :: .word postName :: .group 40 args :: tail ←
    AsyncFunctions.Reader.annotation typed true after | none
  _root_.guard (spec == letters "function" && postName == name ++ Effect.ensures)
  let postArgs := args.splitOnP (Item.atCode 44)
  let (postArray,postCapture) ← Arrays.Methods.Reader.inputs typed postArgs.dropLast
  _root_.guard (capture.isSome == postCapture.isSome)
  let result ← AsyncFunctions.Reader.parameter typed (← postArgs.getLast?)
  _root_.guard (postArray != result && postCapture != some result)
  let [.group 123 post] ← AsyncFunctions.Reader.annotation typed false tail | none
  let .binary .eq (.var out) expected :=
    (← Arrays.Methods.Reader.returned text.length post).ungroup | none
  _root_.guard (out == result)
  return ⟨name,array,capture,main,postArray,postCapture,result,expected⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let ⟨name,array,capture,main,postArray,postCapture,result,expected⟩ ← parts typed text
  let body ← reducer typed text.length array capture main
  let ([],contract) ← Arrays.Methods.Reader.reduceCall postArray postCapture expected | none
  return ⟨name,array,capture,[],body,postArray,postCapture,result,contract⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) : Prop :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def check (ts js : List Nat) (xs : List Int) (capture : Int) : Option Bool := do
  _root_.guard (NativeArray.valid xs)
  return (← readPair ts js).judge xs capture

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ xs : List Int, xs.length < NativeArray.limit →
    ∀ c : Int, ∃ y, Execution xs (f.step c) (f.initial c) y ∧
      (f.typed xs c).execute = .ok y ∧ (f.post xs c y).execute = .ok true

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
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

theorem execution_agrees (f : File) (xs : List Int) (c y : Int) :
    Execution xs (f.step c) (f.initial c) y ↔ f.execute xs c = .ok y := by
  rw [execution_iff,f.fuses,Except.ok.injEq,eq_comm]

theorem Corresponds.execution (pair : Corresponds ts js f) (xs : List Int) (c : Int) :
    (readTS ts).map (fun source => (source.typed xs c).execute.toOption) =
    (readJS js).map (fun target => target.output xs c) := by
  rw [pair.1,pair.2]
  simp only [Option.map_some,Arrays.Methods.File.output,Arrays.Methods.File.typed_executes,
    Arrays.Methods.File.fuses]
  rfl

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ xs : List Int, xs.length < NativeArray.limit →
      ∀ c : Int, f.judge xs c = true := by
  constructor
  · rintro ⟨g,other,proof⟩ xs legal c
    obtain rfl : g = f := Option.some.inj (other.1.symm.trans pair.1)
    obtain ⟨y,ran,_,post⟩ := proof xs legal c
    exact (g.judge_iff xs c).mpr ⟨y,(execution_agrees g xs c y).mp ran,post⟩
  · intro proof
    refine ⟨f,pair,?_⟩
    intro xs legal c
    obtain ⟨y,out,post⟩ := (f.judge_iff xs c).mp (proof xs legal c)
    exact ⟨y,(execution_agrees f xs c y).mpr out,(f.agrees xs c y).mpr out,post⟩

theorem verify (parsed : readPair ts js = some f)
    (seed : ∀ c, f.initial c = f.expectedInitial c)
    (step : ∀ c a x, f.step c a x = f.expectedStep c a x) : ProgramCorrect ts js :=
  (readPair_iff.mp parsed).correct.mpr fun xs _ c => f.conforms seed step xs c

theorem program_iff :
    ProgramCorrect ts js ↔
      ∀ xs : List Int, xs.length < NativeArray.limit → ∀ c : Int, check ts js xs c = some true := by
  constructor
  · rintro ⟨file,pair,proof⟩ xs legal c
    have ok := pair.correct.mp ⟨file,pair,proof⟩ xs legal c
    simp [check,readPair_iff.mpr pair,_root_.guard,ok,legal]
  · intro accepted
    have empty := accepted [] (by decide) 0
    have parse : (readPair ts js).isSome = true := by
      cases h : readPair ts js <;> simp [check,h,_root_.guard] at empty ⊢
    obtain ⟨file,parsed⟩ := Option.isSome_iff_exists.mp parse
    apply (readPair_iff.mp parsed).correct.mpr
    intro xs legal c
    simpa [check,parsed,_root_.guard,legal] using accepted xs legal c

theorem failed_at (xs : List Int) (capture : Int)
    (failed : check ts js xs capture = some false) : ¬ ProgramCorrect ts js := by
  intro proof
  by_cases legal : xs.length < NativeArray.limit
  · rw [program_iff.mp proof xs legal capture] at failed
    contradiction
  · simp [check,_root_.guard,legal] at failed
    cases failed

end ECMA.AsyncArrayFold
