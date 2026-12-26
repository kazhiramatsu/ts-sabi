import AsyncArrayFindLaw
import AsyncArrayFoldRead

/- The same strict module header and postcondition signature as the
   exhaustive reducer. The implementation either returns the first
   matching element, or assigns it to a fresh local and breaks. The
   postcondition runs find and supplies its own bigint fallback. -/
namespace ECMA.AsyncArrayFind
open Source

namespace Reader

def loop (fuel : Nat) (array : Ident) (captures : List Ident) (items : List Item) :
    Option (Ident × AsyncFunctions.Condition × List Item × Scalar.Expr) := do
  let .word loopKw :: .word suspend :: .group 40 params ::
    .group 123 [.word branch,.group 40 condition,.group 123 matched] :: tail := items | none
  _root_.guard (loopKw == letters "for" && suspend == letters "await" && branch == letters "if")
  let item ← AsyncArrayFold.Reader.header array params
  _root_.guard (Arrays.Methods.Reader.binder array captures item)
  let (expr,[]) ← Scalar.parse fuel 1 condition | none
  let test ← AsyncFunctions.Reader.condition (item :: captures) expr
  return (item,test,matched,← Arrays.Methods.Reader.returned fuel tail)

def breakBody (name item : Ident) (items : List Item) : Bool :=
  match items with
  | [.word dst,.punct 61,.word src,.punct 59,.word leave]
  | [.word dst,.punct 61,.word src,.punct 59,.word leave,.punct 59] =>
    dst == name && src == item && leave == letters "break"
  | _ => false

def search (typed : Bool) (fuel : Nat) (array : Ident) (capture : Option Ident)
    (items : List Item) : Option (Option Ident × Query) := do
  let captures := capture.toList
  if let .word decl :: .word name :: rest := items then
    if decl == letters "let" then
      _root_.guard (Arrays.Methods.Reader.binder array captures name)
      let (seed,.punct 59 :: body) ←
        Scalar.parse fuel 1 (← AsyncArrayFold.Reader.initializer typed rest) | none
      let (item,test,matched,after) ← loop fuel array captures body
      let .var out := after.ungroup | none
      _root_.guard (out == name && item != name && breakBody name item matched)
      return (some name,⟨item,test,← AsyncFunctions.Reader.arithmetic captures seed⟩)
  let (item,test,matched,after) ← loop fuel array captures items
  let .var out := (← Arrays.Methods.Reader.returned fuel matched).ungroup | none
  _root_.guard (out == item)
  return (none,⟨item,test,← AsyncFunctions.Reader.arithmetic captures after⟩)

def post (array : Ident) (capture : Option Ident) (expected : Scalar.Expr) : Option Query := do
  let .binary .coalesce selected fallback := expected.ungroup | none
  let .call (.field (.var source) method)
    (.argsCons (.callback item [] test) .argsNil) := selected.ungroup | none
  let captures := capture.toList
  _root_.guard (source == array && method == letters "find" &&
    Arrays.Methods.Reader.binder array captures item)
  return ⟨item,← AsyncFunctions.Reader.condition (item :: captures) test,
    ← AsyncFunctions.Reader.arithmetic captures fallback⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let ⟨name,array,capture,main,postArray,postCapture,result,expected⟩ ←
    AsyncArrayFold.Reader.parts typed text
  let (localName,body) ← search typed text.length array capture main
  let contract ← post postArray postCapture expected
  return ⟨name,array,capture,localName,body,postArray,postCapture,result,contract⟩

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
    ∀ c : Int, ∃ y, Execution xs f.mode (f.test c) (f.initial c) y ∧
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

theorem Corresponds.execution (pair : Corresponds ts js f) (xs : List Int) (c : Int) :
    (readTS ts).map (fun source => (source.typed xs c).execute.toOption) =
    (readJS js).map (fun target => target.output xs c) := by
  rw [pair.1,pair.2]
  simp only [Option.map_some,File.output,File.typed,Query.typed_executes,Query.searched]

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ xs : List Int, xs.length < NativeArray.limit →
      ∀ c : Int, f.judge xs c = true := by
  constructor
  · rintro ⟨g,other,proof⟩ xs legal c
    obtain rfl : g = f := Option.some.inj (other.1.symm.trans pair.1)
    exact (g.judge_iff xs c).mpr (proof xs legal c)
  · intro proof
    exact ⟨f,pair,fun xs legal c => (f.judge_iff xs c).mp (proof xs legal c)⟩

theorem verify (parsed : readPair ts js = some f)
    (seed : ∀ c, f.initial c = f.spec.seed f.postCapture c)
    (test : ∀ c x, f.test c x = f.spec.test f.postCapture c x) : ProgramCorrect ts js := by
  apply (readPair_iff.mp parsed).correct.mpr
  intro xs _ c
  apply beq_iff_eq.mpr
  change output xs (f.test c) (f.initial c) = output xs (f.spec.test f.postCapture c) _
  rw [funext (test c),seed]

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

theorem short_iff (parsed : readPair ts js = some f) :
    ProgramCorrect ts js ↔ ∀ xs : List Int, xs.length ≤ 2 → ∀ c, f.judge xs c = true :=
  (readPair_iff.mp parsed).correct.trans f.small_iff

theorem failed_at (xs : List Int) (capture : Int)
    (failed : check ts js xs capture = some false) : ¬ ProgramCorrect ts js := by
  intro proof
  by_cases legal : xs.length < NativeArray.limit
  · rw [program_iff.mp proof xs legal capture] at failed
    contradiction
  · simp [check,_root_.guard,legal] at failed
    cases failed

end ECMA.AsyncArrayFind
