import ForOf
import AsyncRead

/- Independent TS and JS readers for a dense bigint-array parameter,
   one accumulator, a synchronous for-of loop, and a private specification
   comparing the returned bigint with an independently initialized reduce.
   The callback is closed over just its two bigint arguments. -/
namespace ECMA.ForOf
open Source AsyncFunctions Loops

structure File where
  name : Ident
  array : Ident
  body : Body
  postArray : Ident
  postResult : Ident
  spec : Reducer
  deriving DecidableEq

namespace Reader

private def arrayParameter (typed : Bool) : List Item → Option Ident
  | .word name :: rest => do
    _root_.guard (Effect.Reader.binding name)
    if typed then
      let [.punct 58, .word ro, .word b, .group 91 []] := rest | none
      _root_.guard (ro == letters "readonly" && b == letters "bigint")
    else _root_.guard rest.isEmpty
    return name
  | _ => none

private def annotation (typed : Bool) (items : List Item) : Option (List Item) := do
  if !typed then return items
  let .punct 58 :: .word b :: rest := items | none
  _root_.guard (b == letters "bigint")
  return rest

-- Require explicit statement terminators and disallow line breaks after
-- jump keywords or before a postfix update. Split operators stay split.
private def safeLine (line : List Nat) : Bool :=
  match (lex line).bind List.getLast? with
  | some (.word w) => w == letters "else"
  | _ => true

private def contiguous : List Nat → Bool
  | [] => true
  | c :: cs =>
    !([42,43,45,60,62].contains c && cs.head?.any space &&
      (cs.dropWhile space).head? == some 61) && contiguous cs

private def items (text : List Nat) : Option (List Item) := do
  _root_.guard (text.all fun c => c < 128 && ![0,34,35,39,47,92,96].contains c)
  _root_.guard (contiguous text && (text.splitOnP lineEnd).all safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  group [] [] tokens

private def scalar (fuel : Nat) (raw : List Item) : Option Scalar.Expr := do
  let (e, []) ← Scalar.parse fuel 1 raw | none
  return e

private def expression (names : List Ident) : Scalar.Expr → Option Expression
  | .grouped e => expression names e
  | .branch test yes no => do
    some (.branch (← AsyncFunctions.Reader.condition names test)
      (← expression names yes) (← expression names no))
  | e => do some (.arithmetic (← AsyncFunctions.Reader.arithmetic names e))

private def seed (fuel : Nat) (raw : List Item) : Option Arithmetic := do
  AsyncFunctions.Reader.arithmetic [] (← scalar fuel raw)

private def line (raw : List Item) : Option (List Item × List Item) := do
  let (stmt, .punct 59 :: tail) := raw.span fun t => !t.atCode 59 | none
  some (stmt, tail)

private def arm : List Item → Option (List Item × List Item)
  | .group 123 body :: rest => some (body, rest)
  | raw => do
    let (single, tail) ← line raw
    _root_.guard (!single.head?.any (Item.named "if"))
    some (single ++ [.punct 59], tail)

def lower (finish : Arithmetic → Block) : Expression → Block
  | .arithmetic e => finish e
  | .branch test yes no => .branch test (lower finish yes) (lower finish no)

def write (acc : Ident) (op : Nat) (e : Arithmetic) : Block :=
  let rhs := match op with
    | 43 => Arithmetic.add (.var acc) e
    | 45 => .sub (.var acc) e
    | 42 => .mul (.var acc) e
    | _ => e
  .update ⟨.first, rhs⟩

private def statement (fuel : Nat) (acc item : Ident) (label : Option Ident)
    (raw : List Item) : Option Block := do
  if let .word kw :: rest := raw then
    if kw == letters "break" || kw == letters "continue" then
      let target ← match rest with
        | [] => some none
        | [.word id] => if some id == label then some (some id) else none
        | _ => none
      return .jump (if kw == letters "break" then .brk target else .cont target)
    if kw == letters "return" then
      return lower Block.ret (← expression [acc, item] (← scalar fuel rest))
    if kw == letters "throw" then
      return lower Block.raise (← expression [acc, item] (← scalar fuel rest))
  match raw with
  | [.increment, .word n] | [.word n, .increment] =>
    if n == acc then some (write acc 43 (.big 1)) else none
  | [.decrement, .word n] | [.word n, .decrement] =>
    if n == acc then some (write acc 45 (.big 1)) else none
  | .word n :: rest => do
    _root_.guard (n == acc)
    let (op, rhs) ← match rest with
      | .punct 61 :: rhs => some (61, rhs)
      | .punct op :: .punct 61 :: rhs => if [42,43,45].contains op then some (op,rhs) else none
      | _ => none
    return lower (write acc op) (← expression [acc, item] (← scalar fuel rhs))
  | _ => none

private def block (acc item : Ident) (label : Option Ident) : Nat → List Item → Option Block
  | 0, _ => none
  | _ + 1, [] => some .done
  | fuel + 1, raw => do
    let (head, tail) ←
      if raw.head?.any (Item.named "if") then do
        let .word _ :: .group 40 test :: xs := raw | none
        let cond ← AsyncFunctions.Reader.condition [acc,item] (← scalar fuel test)
        let (yes, after) ← arm xs
        let (no, tail) ← if after.head?.any (Item.named "else") then arm after.tail
          else some ([], after)
        some (Block.branch cond (← block acc item label fuel yes)
          (← block acc item label fuel no), tail)
      else do
        let (single, rest) ← line raw
        some (← statement fuel acc item label single, rest)
    if tail.isEmpty then return head
    return .seq head (← block acc item label fuel tail)

private def implementation (typed : Bool) (fuel : Nat) (array : Ident)
    (raw : List Item) : Option Body := do
  let (.word kw :: .word acc :: rest, after) ← line raw | none
  _root_.guard (kw == letters "let" && Effect.Reader.binding acc && acc != array)
  let .punct 61 :: init ←
    if rest.head?.any (Item.atCode 58) then annotation typed rest else some rest | none
  let first ← seed fuel init
  let (label, after) ← match after with
    | .word name :: .punct 58 :: more => do
      _root_.guard (Effect.Reader.binding name)
      some (some name, more)
    | _ => some (none, after)
  let [.word loop, .group 40 [.word binding, .word item, .word prep, .word xs],
    .group 123 body, .word ret, .word result, .punct 59] := after | none
  _root_.guard (loop == letters "for" && binding == letters "const" &&
    Effect.Reader.binding item && item != array && item != acc &&
    prep == letters "of" && xs == array && ret == letters "return" && result == acc)
  some ⟨acc, item, label, first, ← block acc item label fuel body⟩

private def reducer (fuel : Nat) (array result : Ident) (body : List Item) : Option Reducer := do
  let [.word ret, .word output, .equal true true, .word xs, .punct 46, .word method,
    .group 40 args, .punct 59] := body | none
  _root_.guard (ret == letters "return" && output == result && xs == array &&
    method == letters "reduce")
  let [.group 40 [.word state, .punct 44, .word item] :: .arrow :: rhs, initial] :=
    args.splitOnP (Item.atCode 44) | none
  _root_.guard (Effect.Reader.binding state && Effect.Reader.binding item && state != item)
  some ⟨state, item, ← seed fuel initial, ← expression [state, item] (← scalar fuel rhs)⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let .word pub :: .word fn :: .word name :: .group 40 params :: rest ← items text | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name)
  let array ← arrayParameter typed params
  let .group 123 main :: .word spec :: .word specName :: .group 40 args :: rest ←
    annotation typed rest | none
  _root_.guard (spec == letters "function" && specName == name ++ Effect.ensures)
  let [x,y] := args.splitOnP (Item.atCode 44) | none
  let postArray ← arrayParameter typed x
  let postResult ← AsyncFunctions.Reader.parameter typed y
  _root_.guard (postArray != postResult)
  let [.group 123 post] ← AsyncFunctions.Reader.annotation typed false rest | none
  let body ← implementation typed text.length array main
  let contract ← reducer text.length postArray postResult post
  return ⟨name, array, body, postArray, postResult, contract⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def File.observe (f : File) (xs : List Int) := walk f.body.step f.body.initial xs
def File.output (f : File) (xs : List Int) := result (f.observe xs).final
def File.judge (f : File) (xs : List Int) :=
  match f.output xs with
  | some y => strict (.big y) (.big (xs.foldl f.spec.step f.spec.initial))
  | none => false

def check (ts js : List Nat) (xs : List Int) : Option Bool := do
  _root_.guard (NativeArray.valid xs)
  return (← readPair ts js).judge xs

def Invoked (reading : Option File) (name : Ident) (xs : List Int)
    (obs : Observation) : Prop :=
  ∃ f, reading = some f ∧ name = f.name ∧ Valid xs ∧ Visits f.body.step xs 0 f.body.initial obs

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ xs : List Int, Valid xs →
    ∃ obs y, Invoked (readTS ts) f.name xs obs ∧ Invoked (readJS js) f.name xs obs ∧
      obs.accounts xs.length ∧ result obs.final = some y ∧ (f.spec.post xs y).execute = .ok true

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

theorem Invoked.unique {reading : Option File} {name : Ident} {xs : List Int}
    {one two : Observation} (ran : Invoked reading name xs one) (also : Invoked reading name xs two) :
    one = two := by
  obtain ⟨_, accepted, _, _, left⟩ := ran
  obtain ⟨_, other, _, _, right⟩ := also
  obtain rfl := Option.some.inj (accepted.symm.trans other)
  exact left.unique right

theorem Corresponds.total (pair : Corresponds ts js f) (xs : List Int) (legal : Valid xs) :
    Invoked (readTS ts) f.name xs (f.observe xs) ∧
    Invoked (readJS js) f.name xs (f.observe xs) ∧ (f.observe xs).accounts xs.length :=
  ⟨⟨f, pair.1, rfl, legal, visits ..⟩, ⟨f, pair.2, rfl, legal, visits ..⟩, accounts ..⟩

theorem File.judge_iff (file : File) (xs : List Int) :
    file.judge xs = true ↔
      ∃ y, file.output xs = some y ∧ (file.spec.post xs y).execute = .ok true := by
  cases h : file.output xs <;> simp [judge, h, strict, Reducer.meets_iff]

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ xs : List Int, Valid xs → f.judge xs = true := by
  constructor
  · rintro ⟨other, also, proof⟩ xs legal
    obtain rfl : other = f := Option.some.inj (also.1.symm.trans pair.1)
    obtain ⟨_, y, source, _, _, value, post⟩ := proof xs legal
    obtain rfl := source.unique (pair.total xs legal).1
    exact (File.judge_iff ..).mpr ⟨y, value, post⟩
  · intro proof
    refine ⟨f, pair, fun xs legal => ?_⟩
    obtain ⟨source, target, count⟩ := pair.total xs legal
    obtain ⟨y, value, post⟩ := (f.judge_iff xs).mp (proof xs legal)
    exact ⟨f.observe xs, y, source, target, count, value, post⟩

-- Only the empty-array initialization and the arbitrary single-step
-- rule need arithmetic proofs. Induction covers every suffix length.
theorem verify (parsed : readPair ts js = some f)
    (initial : f.body.initial = f.spec.initial) (safe : ∀ a x, f.body.safe f.spec a x) :
    ProgramCorrect ts js := by
  apply (readPair_iff.mp parsed).correct.mpr
  intro xs _
  apply (f.judge_iff xs).mpr
  exact ⟨_, f.body.refines f.spec initial safe xs, (f.spec.meets_iff xs _).mpr rfl⟩

theorem program_iff :
    ProgramCorrect ts js ↔ ∀ xs : List Int, Valid xs → check ts js xs = some true := by
  constructor
  · rintro ⟨file, pair, proof⟩ xs legal
    have ok := pair.correct.mp ⟨file, pair, proof⟩ xs legal
    simp [check, readPair_iff.mpr pair, _root_.guard, ok, (valid_iff xs).mp legal]
  · intro accepted
    have empty := accepted [] (by change 0 < 4294967296; decide)
    have parse : (readPair ts js).isSome = true := by
      cases h : readPair ts js <;> simp [check, h, _root_.guard] at empty ⊢
    obtain ⟨file, parsed⟩ := Option.isSome_iff_exists.mp parse
    apply (readPair_iff.mp parsed).correct.mpr
    intro xs legal
    simpa [check, parsed, _root_.guard, (valid_iff xs).mp legal] using accepted xs legal

theorem failed_at (xs : List Int) (failed : check ts js xs = some false) :
    ¬ ProgramCorrect ts js := by
  intro valid
  by_cases legal : xs.length < NativeArray.limit
  · rw [program_iff.mp valid xs ((valid_iff xs).mpr legal)] at failed
    contradiction
  · simp [check, _root_.guard, legal] at failed
    cases failed

end ECMA.ForOf
