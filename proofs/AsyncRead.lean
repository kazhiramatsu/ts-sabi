import AsyncCode
import EffectRead

/- A closed module with one exported async bigint function and its
   read-only postcondition. Both source texts must supply the complete
   program. The only type erasure is at explicitly recognized boundaries.
   Statements use semicolons and blocks. The accepted spelling uses ASCII,
   decimal bigint literals and no comments, escapes or automatic semicolons.
   Parsing fuel bounds nesting in the text, never arguments or execution. -/
namespace ECMA.AsyncFunctions
open Source Objects

structure File where
  name : Ident
  param : Ident
  code : Code
  postInput : Ident
  postResult : Ident
  post : Condition
  deriving DecidableEq

namespace Reader

def safeLine (line : List Nat) : Bool :=
  match (lex line).bind List.getLast? with
  | some (.word w) => !(["async", "return", "throw"].any fun k => w == letters k)
  | _ => true

-- Grouping deliberately treats < and = as separate punctuation. A
-- comparison cannot join them across whitespace to create <= or >=.
def contiguous : List Nat → Bool
  | [] => true
  | c :: cs =>
    !((c == 60 || c == 62) && cs.head?.any space && (cs.dropWhile space).head? == some 61) &&
      contiguous cs

def clean : Token → Bool
  | .word w =>
    !numberHead w || w == letters "0n" ||
      (w.head? != some 48 && w.getLast? == some 110 && w.dropLast.all decimalDigit)
  | _ => true

def arithmetic (names : List Ident) : Scalar.Expr → Option Arithmetic
  | .var x => do _root_.guard (names.contains x); some (.var x)
  | .big n => some (.big n)
  | .grouped e => arithmetic names e
  | .neg e => (arithmetic names e).map .neg
  | .binary .add l r => do some (.add (← arithmetic names l) (← arithmetic names r))
  | .binary .sub l r => do some (.sub (← arithmetic names l) (← arithmetic names r))
  | .binary .mul l r => do some (.mul (← arithmetic names l) (← arithmetic names r))
  | _ => none

private def comparison : Scalar.Binary → Option Comparison
  | .eq => some .eq
  | .ne => some .ne
  | .lt => some .lt
  | .gt => some .gt
  | .le => some .le
  | .ge => some .ge
  | _ => none

def condition (names : List Ident) : Scalar.Expr → Option Condition
  | .bool b => some (.bool b)
  | .grouped e => condition names e
  | .not e => (condition names e).map .not
  | .binary .andOp l r => do some (.and (← condition names l) (← condition names r))
  | .binary .orOp l r => do some (.or (← condition names l) (← condition names r))
  | .binary op l r => do
    some (.compare (← comparison op) (← arithmetic names l) (← arithmetic names r))
  | .branch c y n => do some (.branch (← condition names c) (← condition names y) (← condition names n))
  | _ => none

-- Parse AwaitExpression at unary precedence and reparse the remainder
-- with an unspellable identifier representing its result. This preserves
-- the distinction between await x + 1n and await (x + 1n).
private def value (names : List Ident) (fuel : Nat) (items : List Item) :
    Option (Operand × List Item) := do
  if items.head?.any (Item.named "await") then
    let (arg, tail) ← Scalar.parse fuel Scalar.unaryPrecedence items.tail
    let (after, rest) ← Scalar.parse fuel 1 (.word [] :: tail)
    return (.awaited (← arithmetic names arg) (← arithmetic ([] :: names) after), rest)
  let (e, rest) ← Scalar.parse fuel 1 items
  return (.plain (← arithmetic names e), rest)

private def initializer (typed : Bool) : List Item → Option (List Item)
  | .punct 61 :: rest => some rest
  | .punct 58 :: .word ty :: .punct 61 :: rest => do
    _root_.guard (typed && ty == letters "bigint")
    some rest
  | _ => none

private def catchArm (names : List Ident) (items : List Item) :
    Option (Ident × List Item × List Item) := do
  let .word kw :: tail := items | none
  _root_.guard (kw == letters "catch")
  match tail with
  | .group 123 handler :: rest => some ([], handler, rest)
  | .group 40 [.word param] :: .group 123 handler :: rest => do
    _root_.guard (Effect.Reader.binding param && !names.contains param)
    some (param, handler, rest)
  | _ => none

def block (typed : Bool) : Nat → List Ident → List Item → Option Code
  | 0, _, _ => none
  | _ + 1, _, [] => some .done
  | fuel + 1, names, .word kw :: items => do
    if kw == letters "return" || kw == letters "throw" then
      let (v, [.punct 59]) ← value names fuel items | none
      return if kw == letters "return" then .ret v else .raise v
    if kw == letters "const" then
      let .word name :: rest := items | none
      _root_.guard (Effect.Reader.binding name && !names.contains name)
      let init ← initializer typed rest
      let (v, .punct 59 :: tail) ← value names fuel init | none
      return .bind name v (← block typed fuel (name :: names) tail)
    if kw == letters "await" then
      let (v, .punct 59 :: tail) ← value names fuel (.word kw :: items) | none
      return .bind [] v (← block typed fuel names tail)
    if kw == letters "if" then
      let .group 40 raw :: .group 123 yes :: rest := items | none
      let (e, []) ← Scalar.parse fuel 1 raw | none
      let test ← condition names e
      let (no, tail) := match rest with
        | .word alt :: .group 123 body :: more =>
          if alt == letters "else" then (body, more) else ([], rest)
        | _ => ([], rest)
      return .branch test (← block typed fuel names yes) (← block typed fuel names no)
        (← block typed fuel names tail)
    if kw == letters "try" then
      let .group 123 raw :: rest := items | none
      let main ← block typed fuel names raw
      if rest.head?.any (Item.named "catch") then
        let (param, arm, tail) ← catchArm names rest
        let handler ← block typed fuel (param :: names) arm
        if tail.head?.any (Item.named "finally") then
          let .word _ :: .group 123 cleanup :: more := tail | none
          return .cleanup (.handle main param handler .done)
            (← block typed fuel names cleanup) (← block typed fuel names more)
        return .handle main param handler (← block typed fuel names tail)
      let .word fin :: .group 123 cleanup :: tail := rest | none
      _root_.guard (fin == letters "finally")
      return .cleanup main (← block typed fuel names cleanup) (← block typed fuel names tail)
    none
  | _, _, _ => none

def parameter (typed : Bool) : List Item → Option Ident
  | .word name :: tail => do
    _root_.guard (Effect.Reader.binding name)
    if typed then
      let [.punct 58, .word t] := tail | none
      _root_.guard (t == letters "bigint")
    else _root_.guard tail.isEmpty
    return name
  | _ => none

def annotation (typed async : Bool) (items : List Item) : Option (List Item) := do
  if !typed then return items
  if async then
    let .punct 58 :: .word p :: .punct 60 :: .word b :: .punct 62 :: tail := items | none
    _root_.guard (p == letters "Promise" && b == letters "bigint")
    return tail
  let .punct 58 :: .word b :: tail := items | none
  _root_.guard (b == letters "boolean")
  return tail

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard (contiguous text && (text.splitOnP lineEnd).all safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all clean)
  let .word pub :: .word modifier :: .word fn :: .word name :: .group 40 params :: rest ←
    group [] [] tokens | none
  _root_.guard (pub == letters "export" && modifier == letters "async" &&
    fn == letters "function" && Effect.Reader.binding name && !Effect.specName name)
  let param ← parameter typed params
  let .group 123 main :: .word spec :: .word specName :: .group 40 args :: rest ←
    annotation typed true rest | none
  _root_.guard (spec == letters "function" && specName == name ++ Effect.ensures)
  let [x,y] := args.splitOnP (Item.atCode 44) | none
  let postInput ← parameter typed x
  let postResult ← parameter typed y
  _root_.guard (postInput != postResult)
  let [.group 123 (.word ret :: values)] ← annotation typed false rest | none
  _root_.guard (ret == letters "return")
  let (expr, [.punct 59]) ← Scalar.parse text.length 1 values | none
  let post ← condition [postInput, postResult] expr
  let code ← block typed (text.length + 1) [param] main
  return ⟨name, param, code, postInput, postResult, post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if f.post.names ⊆ [f.postInput, f.postResult] then some f else none

theorem closed {text : List Nat} {typed : Bool} {f : File} (h : read typed text = some f) :
    f.post.names ⊆ [f.postInput, f.postResult] := by
  obtain ⟨_, _, later⟩ := Option.bind_eq_some_iff.mp h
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

def File.locals (f : File) (x : Int) := Effect.put (fun _ => 0) f.param x
def File.args (f : File) (x y : Int) :=
  Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postResult y
def File.output (f : File) (x : Int) := f.code.eval (f.locals x)

def File.judge (f : File) (x : Int) : Bool :=
  match f.output x with
  | .returned y => f.post.eval (f.args x y)
  | _ => false

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x

def runFile (reading : Option File) (name : Ident) (x : Int) (host : Promises.Host) (jobs : Nat) :
    Option (Ref × State) := do
  let f ← reading
  _root_.guard (name == f.name)
  run host (f.code.lower (f.locals x)) jobs {}

-- The postcondition must actually evaluate to true in the untyped
-- small-step semantics using exactly its two declared arguments.
def File.Meets (f : File) (x y : Int) : Prop :=
  Effect.Evaluates [f.postInput, f.postResult] [] (f.args x y) f.post.expr (.ok (.bool true))

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ (x : Int) (host : Promises.Host),
    ∃ (n : Nat) (t : State) (y : Int),
      runFile (readTS ts) f.name x host n = some (1, t) ∧
      runFile (readJS js) f.name x host n = some (1, t) ∧
      t.world.promises 1 = some (.fulfilled (.big y)) ∧ t.world.jobs = [] ∧ f.Meets x y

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int)
    (host : Promises.Host) (n : Nat) :
    runFile (readTS ts) name x host n = runFile (readJS js) name x host n := by
  rw [pair.1, pair.2]

theorem Corresponds.total (pair : Corresponds ts js f) (x : Int) (host : Promises.Host) :
    ∃ n t, runFile (readTS ts) f.name x host n = some (1, t) ∧
      runFile (readJS js) f.name x host n = some (1, t) ∧
      t.world.promises 1 = some (.settled (exitOutcome (f.output x).completion)) ∧
      t.world.jobs = [] := by
  obtain ⟨n, t, ran, result, idle⟩ := f.code.total host (f.locals x)
  exact ⟨n, t, by simp [runFile, pair.1, _root_.guard, ran],
    by simp [runFile, pair.2, _root_.guard, ran], result, idle⟩

theorem Corresponds.post_iff (pair : Corresponds ts js f) (x y : Int) :
    f.Meets x y ↔ f.post.eval (f.args x y) = true := by
  have actual := Effect.evaluate_sound (f.post.agrees (f.args x y) (Reader.closed pair.1))
  constructor
  · intro proof
    simpa using Effect.Evaluates.unique actual proof
  · intro ok
    rw [ok] at actual
    exact actual

-- Closed runs do not choose an arbitrary job bound to justify a result.
-- The first state with an empty queue is the unique terminal state.
private theorem idle_unique {host : Promises.Host} {s t : State} {n : Nat}
    (idle : s.world.jobs = []) (ran : advance host n s = some t) : s = t := by
  cases n with
  | zero => cases ran; rfl
  | succ => simp [advance, step, Promises.step, idle] at ran

theorem advance_unique {host : Promises.Host} {s t u : State} {n m : Nat}
    (left : advance host n s = some t) (right : advance host m s = some u)
    (tDone : t.world.jobs = []) (uDone : u.world.jobs = []) : t = u := by
  induction n generalizing m s with
  | zero => cases left; exact idle_unique tDone right
  | succ n ih =>
    cases m with
    | zero => cases right; exact (idle_unique uDone left).symm
    | succ m =>
      rw [advance] at left right
      obtain ⟨⟨_, msg⟩, stepped, left⟩ := Option.bind_eq_some_iff.mp left
      rw [stepped] at right
      cases msg with
      | some => cases left
      | none => exact ih left right

theorem run_unique {host : Promises.Host} {body : Body} {s t u : State} {p : Ref} {n m : Nat}
    (left : run host body n s = some (p, t)) (right : run host body m s = some (p, u))
    (tDone : t.world.jobs = []) (uDone : u.world.jobs = []) : t = u := by
  unfold run at left right
  obtain ⟨⟨_, _⟩, began, left⟩ := Option.bind_eq_some_iff.mp left
  rw [began] at right
  obtain ⟨_, first, same⟩ := Option.bind_eq_some_iff.mp left
  cases same
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    pure, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_right] at right
  exact advance_unique first right tDone uDone

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x : Int, f.judge x = true := by
  constructor
  · rintro ⟨other, also, verified⟩ x
    obtain rfl : other = f := Option.some.inj (also.1.symm.trans pair.1)
    obtain ⟨n, t, y, ran, _, status, idle, post⟩ := verified x {}
    obtain ⟨m, u, actual, _, result, done⟩ := pair.total x {}
    simp [runFile, pair.1, _root_.guard] at ran actual
    obtain rfl := run_unique ran actual idle done
    rw [status] at result
    have returned : other.output x = .returned y := by
      cases h : other.output x <;>
        simp [h, Exit.completion, exitOutcome, Promises.Status.settled, Val.big, Val.undef] at result
      exact congrArg Exit.returned result.symm
    simp [File.judge, returned, (pair.post_iff x y).mp post]
  · intro verified
    refine ⟨f, pair, ?_⟩
    intro x host
    obtain ⟨n, t, source, target, result, done⟩ := pair.total x host
    have ok := verified x
    cases value : f.output x with
    | normal | raised => simp [File.judge, value] at ok
    | returned y =>
      rw [value] at result
      exact ⟨n, t, y, source, target, result, done, (pair.post_iff x y).mpr
        (by simpa [File.judge, value] using ok)⟩

theorem verify (parsed : readPair ts js = some f) (verified : ∀ x : Int, f.judge x = true) :
    ProgramCorrect ts js :=
  (readPair_iff.mp parsed).correct.mpr verified

theorem program_iff : ProgramCorrect ts js ↔ ∀ x : Int, check ts js x = some true := by
  constructor
  · rintro ⟨file, pair, proof⟩
    intro x
    simp [check, readPair_iff.mpr pair, pair.correct.mp ⟨file, pair, proof⟩ x]
  · intro accepted
    obtain ⟨file, parsed, _⟩ := Option.map_eq_some_iff.mp (accepted 0)
    apply verify parsed
    intro x
    simpa [check, parsed] using accepted x

theorem failed_at (x : Int) (failed : check ts js x = some false) : ¬ ProgramCorrect ts js := by
  intro valid
  rw [program_iff.mp valid x] at failed
  contradiction

end ECMA.AsyncFunctions
