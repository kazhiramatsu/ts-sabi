import Generator
import EffectRead

/- Closed synchronous generator modules. One bigint parameter supplies
   arithmetic operands. A value supplied to next can be any JS value,
   including a reference. It can be tested or forwarded directly.
   Type annotations never participate in resume or expression evaluation. -/
namespace ECMA.Generators
open Objects Source

inductive Arithmetic where
  | input
  | big (n : Int)
  | neg (e : Arithmetic)
  | add (l r : Arithmetic)
  | sub (l r : Arithmetic)
  | mul (l r : Arithmetic)
  deriving DecidableEq

def Arithmetic.eval (x : Int) : Arithmetic → Int
  | .input => x
  | .big n => n
  | .neg e => -(e.eval x)
  | .add l r => l.eval x + r.eval x
  | .sub l r => l.eval x - r.eval x
  | .mul l r => l.eval x * r.eval x

inductive Operand where
  | bigint (expr : Arithmetic)
  | received
  | awaited (val : Operand)
  deriving DecidableEq

-- The async interpreter performs the wait. This projection gives only
-- the argument value. Sync readers check that no await is present.
def Operand.eval (x : Int) (sent : Val) : Operand → Val
  | .bigint e => .big (e.eval x)
  | .received => sent
  | .awaited v => v.eval x sent

def Operand.sync : Operand → Bool
  | .awaited _ => false
  | _ => true

-- One immutable received value may be in scope at a time. Each nested
-- block closes over its own context and restores the enclosing bindings.
inductive Code where
  | done
  | emit (v : Operand) (tail : Code)
  | receive (name : Ident) (v : Operand) (tail : Code)
  | ret (v : Operand)
  | retYield (v : Operand)
  | raise (v : Operand)
  | branch (test : Operand) (yes no tail : Code)
  | protect (body cleanup tail : Code)
  deriving DecidableEq

def Code.sync : Code → Bool
  | .done => true
  | .emit v tail | .receive _ v tail => v.sync && tail.sync
  | .ret v | .retYield v | .raise v => v.sync
  | .branch test yes no tail => test.sync && yes.sync && no.sync && tail.sync
  | .protect body cleanup tail => body.sync && cleanup.sync && tail.sync

def Code.exits : Code → Bool
  | .done => false
  | .emit _ tail | .receive _ _ tail => tail.exits
  | .ret _ | .retYield _ | .raise _ => true
  | .branch _ yes no tail => yes.exits && no.exits || tail.exits
  | .protect body cleanup tail => body.exits || cleanup.exits || tail.exits

def Code.body (x : Int) (sent : Val) : Code → Body
  | .done => .done
  | .emit v tail => .yield (v.eval x sent) fun _ => tail.body x sent
  | .receive _ v tail => .yield (v.eval x sent) fun arg => tail.body x arg
  | .ret v => .ret (v.eval x sent)
  | .retYield v => .yield (v.eval x sent) .ret
  | .raise v => .raise (.thrown (v.eval x sent))
  | .branch test yes no tail =>
    (Body.branch (test.eval x sent) (yes.body x sent) (no.body x sent)).followedBy (tail.body x sent)
  | .protect main cleanup tail =>
    ((main.body x sent).tryFinally (cleanup.body x sent)).followedBy (tail.body x sent)

structure File where
  name : Ident
  param : Ident
  code : Code
  deriving DecidableEq

def File.start (f : File) (x : Int) : State := .suspendedStart (f.code.body x .undef)

namespace Reader

inductive Mode where
  | sync | async
  deriving DecidableEq

-- Restrict spellings to unescaped ASCII without comments. Reject line
-- terminators after restricted keywords before discarding whitespace.
private def safeLine (line : List Nat) : Bool :=
  match (lex line).bind List.getLast? with
  | some (.word w) => !(["yield","throw","return","async"].any fun k => w == letters k)
  | _ => true

private def clean (token : Token) : Bool :=
  match token with
  | .word w =>
    !numberHead w || w == letters "0n" ||
      (w.head? != some 48 && w.getLast? == some 110 && w.dropLast.all decimalDigit)
  | _ => true

private def arithmetic (x : Ident) : Scalar.Expr → Option Arithmetic
  | .var y => if y == x then some .input else none
  | .big n => some (.big n)
  | .grouped e => arithmetic x e
  | .neg e => (arithmetic x e).map .neg
  | .binary .add l r => do some (.add (← arithmetic x l) (← arithmetic x r))
  | .binary .sub l r => do some (.sub (← arithmetic x l) (← arithmetic x r))
  | .binary .mul l r => do some (.mul (← arithmetic x l) (← arithmetic x r))
  | _ => none

private def operand (x : Ident) (captured : Option Ident) (fuel : Nat) (items : List Item) :
    Option (Operand × List Item) := do
  let (e, rest) ← Scalar.parse fuel 1 items
  if let .var y := e.ungroup then
    if captured == some y then return (.received, rest)
  some (.bigint (← arithmetic x e), rest)

-- Await binds a single argument. An unparenthesized binary expression
-- would require evaluation of its right operand after the wait.
private def value (x : Ident) (captured : Option Ident) (fuel : Nat) (items : List Item) :
    Option (Operand × List Item) := do
  if let .word kw :: arg :: rest := items then
    if kw == letters "await" then
      let (v, []) ← operand x captured fuel [arg] | none
      return (.awaited v, rest)
  operand x captured fuel items

private def block (x : Ident) : Nat → Option Ident → List Item → Option Code
  | 0, _, _ => none
  | _ + 1, _, [] => some .done
  | fuel + 1, captured, .word keyword :: items => do
    if keyword == letters "yield" then
      let (v, .punct 59 :: rest) ← value x captured fuel items | none
      return .emit v (← block x fuel captured rest)
    if keyword == letters "const" then
      let .word name :: .punct 61 :: .word y :: rest := items | none
      _root_.guard (captured.isNone && Effect.Reader.binding name && name != x &&
        y == letters "yield")
      let (v, .punct 59 :: rest) ← value x captured fuel rest | none
      return .receive name v (← block x fuel (some name) rest)
    if keyword == letters "return" then
      let forwards := items.head?.any (Item.named "yield")
      let (v, [.punct 59]) ← value x captured fuel (if forwards then items.drop 1 else items) | none
      return if forwards then .retYield v else .ret v
    if keyword == letters "throw" then
      let (v, [.punct 59]) ← value x captured fuel items | none
      return .raise v
    if keyword == letters "if" then
      let .group 40 raw :: .group 123 yes :: rest := items | none
      let (test, []) ← operand x captured fuel raw | none
      let (no, tail) := match rest with
        | .word alt :: .group 123 body :: more =>
          if alt == letters "else" then (body, more) else ([], rest)
        | _ => ([], rest)
      return .branch test (← block x fuel captured yes) (← block x fuel captured no)
        (← block x fuel captured tail)
    if keyword == letters "try" then
      let .group 123 main :: .word fin :: .group 123 cleanup :: rest := items | none
      _root_.guard (fin == letters "finally")
      return .protect (← block x fuel captured main) (← block x fuel captured cleanup)
        (← block x fuel captured rest)
    none
  | _, _, _ => none

private def signature (mode : Mode) (typed localProducer : Bool) (params : List Item) (tail : List Item) :
    Option (Ident × List Item) := do
  if typed then
    let [.word x, .punct 58, .word t] := params | none
    let [.punct 58, .word g, .punct 60, .word y, .punct 44, .word r,
      .punct 44, .word n, .punct 62, .group 123 body] := tail | none
    let expected := if mode == .sync then "Generator" else "AsyncGenerator"
    let nextType := if localProducer then "undefined" else "bigint"
    _root_.guard (g == letters expected && [t,y,r].all (· == letters "bigint") &&
      n == letters nextType)
    return (x, body)
  let [.word x] := params | none
  let [.group 123 body] := tail | none
  some (x, body)

private def decode (mode : Mode) (typed localProducer : Bool) (text : List Nat)
    (acceptSent : Bool := false) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard ((text.splitOnP lineEnd).all safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all clean)
  let items ← group [] [] tokens
  let header ← if localProducer then some items else do
    let .word pub :: header := items | none
    _root_.guard (pub == letters "export")
    some header
  let header ← if mode == .async then do
      let .word modifier :: rest := header | none
      _root_.guard (modifier == letters "async")
      some rest
    else some header
  let .word fn :: .punct 42 :: .word name :: .group 40 raw :: tail := header | none
  _root_.guard (fn == letters "function" && Effect.Reader.binding name)
  let (x, body) ← signature mode typed (localProducer && !acceptSent) raw tail
  _root_.guard (Effect.Reader.binding x)
  let code ← block x (text.length + 1) none body
  _root_.guard code.exits
  some ⟨name, x, code⟩

def readAs (mode : Mode) (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode mode typed false text
  if mode == .async || f.code.sync then some f else none

-- A private producer used only by for-await-of receives undefined
-- at each next call. Requiring bigint here would cause TS2763.
def readPrivateAsync (typed : Bool) (text : List Nat) : Option File :=
  decode .async typed true text

-- Explicit next(bigint) calls use the generator's bigint input type.
def readPrivateQueue (typed : Bool) (text : List Nat) : Option File :=
  decode .async typed true text true

def read := readAs .sync

theorem sync_only {typed : Bool} {text : List Nat} {f : File}
    (hit : read typed text = some f) : f.code.sync = true := by
  unfold read readAs at hit
  obtain ⟨g, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  simp at hit
  rcases hit with ⟨clean, rfl⟩
  exact clean

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f

def runFile (reading : Option File) (name : Ident) (x : Int) (h : Objects.Heap)
    (qs : List Request) : Option Batch := do
  let f ← reading
  if name = f.name then drive (f.start x) h qs else none

-- There are no host callbacks in this fragment. This invariant ensures
-- total execution for every sequence of requests, even ones that ignore
-- the TypeScript type stated for the argument to next.
inductive PureBody : Body → Prop where
  | finish : PureBody (.finish e)
  | pause (all : ∀ q, PureBody (k q)) : PureBody (.pause v k)

variable {b c : Body} {s t : State} {h : Objects.Heap} {qs : List Request}
    {rs : List Reply} {ts js : List Nat} {file : File}

theorem PureBody.bindExit (pure : PureBody b) {k : Exit → Body} (all : ∀ e, PureBody (k e)) :
    PureBody (b.bindExit k) := by
  induction pure with
  | finish => exact all _
  | pause _ ih => exact .pause ih

theorem PureBody.yield (v : Val) {k : Val → Body} (all : ∀ x, PureBody (k x)) :
    PureBody (.yield v k) := by
  refine .pause ?_
  intro req
  cases req with
  | next => exact all _
  | «return» | throw => exact .finish

theorem PureBody.followedBy (first : PureBody b) (tail : PureBody c) :
    PureBody (b.followedBy c) := by
  refine first.bindExit ?_
  intro e
  cases e with
  | normal => exact tail
  | returned | raised => exact .finish

theorem PureBody.tryFinally (main : PureBody b) (cleanup : PureBody c) :
    PureBody (b.tryFinally c) := by
  refine main.bindExit fun saved => cleanup.bindExit ?_
  intro e
  cases e <;> exact .finish

theorem Code.pure (code : Code) (x : Int) (sent : Val) : PureBody (code.body x sent) := by
  induction code generalizing sent with
  | done | ret | raise => exact .finish
  | emit _ _ ih => exact .yield _ (fun _ => ih sent)
  | receive _ _ _ ih => exact .yield _ ih
  | retYield => exact .yield _ (fun _ => .finish)
  | branch test yes no tail y n rest =>
    rw [Code.body, Body.branch]
    split
    · exact (y sent).followedBy (rest sent)
    · exact (n sent).followedBy (rest sent)
  | protect _ _ _ main cleanup tail =>
    exact ((main sent).tryFinally (cleanup sent)).followedBy (tail sent)

inductive Idle : State → Prop where
  | start (pure : PureBody body) : Idle (.suspendedStart body)
  | suspended (all : ∀ q, PureBody (k q)) : Idle (.suspendedYield k)
  | completed : Idle .completed

theorem Idle.not_executing (idle : Idle s) : s ≠ .executing := by
  cases idle <;> nofun

theorem Idle.step (idle : Idle s) (q : Request) (h : Objects.Heap) :
    ∃ after reply, Resumes s q h ⟨after, h, reply, []⟩ ∧ Idle after := by
  cases idle with
  | completed => exact ⟨_, _, .completed, .completed⟩
  | start pure =>
    cases q with
    | «return» => exact ⟨_, _, .startReturn, .completed⟩
    | throw => exact ⟨_, _, .startThrow, .completed⟩
    | next =>
      cases pure with
      | finish => exact ⟨_, _, .start .finish, .completed⟩
      | pause valid => exact ⟨_, _, .start .pause, .suspended valid⟩
  | @suspended k all =>
    have live := all q
    generalize hit : k q = body at live
    cases live with
    | @finish e =>
      refine ⟨_, _, .suspended (seg := ⟨.exited e, h, []⟩) ?_, .completed⟩
      rw [hit]; exact .finish
    | @pause next v valid =>
      refine ⟨_, _, .suspended (seg := ⟨.yielded v next, h, []⟩) ?_, .suspended valid⟩
      rw [hit]; exact .pause

inductive History (heap : Objects.Heap) : State → List Request → List Reply → State → Prop where
  | done : History heap state [] [] state
  | ask {reply : Reply} (observed : Resumes state q heap ⟨after, heap, reply, []⟩)
      (valid : Step.Valid ⟨after, heap, reply, []⟩)
      (tail : History heap after requests replies last) :
      History heap state (q :: requests) (reply :: replies) last

theorem Idle.total (idle : Idle s) (h : Objects.Heap) (qs : List Request) :
    ∃ rs t, History h s qs rs t ∧ Idle t := by
  induction qs generalizing s with
  | nil => exact ⟨_, _, .done, idle⟩
  | cons q qs ih =>
    obtain ⟨after, reply, ran, safe⟩ := idle.step q h
    obtain ⟨rs, t, tail, last⟩ := ih safe
    exact ⟨_, _, .ask ran (ran.valid idle.not_executing) tail, last⟩

theorem History.drive (history : History h s qs rs t) :
    Generators.drive s h qs = some ⟨t, h, rs, []⟩ := by
  induction history with
  | done => rfl
  | ask head _ _ ih =>
    rw [Generators.drive, resume_iff.mpr head]
    simp only [Option.bind_eq_bind, Option.bind_some, ih]
    rfl

theorem History.unique {rs' : List Reply} {t' : State} (a : History h s qs rs t)
    (b : History h s qs rs' t') : rs = rs' ∧ t = t' := by
  have eq := Option.some.inj (a.drive.symm.trans b.drive)
  cases eq
  exact ⟨rfl, rfl⟩

theorem Corresponds.run_eq (pair : Corresponds ts js file) (name : Ident) (x : Int)
    (h : Objects.Heap) (qs : List Request) :
    runFile (readTS ts) name x h qs = runFile (readJS js) name x h qs := by
  rw [pair.1, pair.2]

theorem Corresponds.total (pair : Corresponds ts js file) (x : Int)
    (h : Objects.Heap) (qs : List Request) :
    ∃ replies final, runFile (readTS ts) file.name x h qs = some ⟨final, h, replies, []⟩ ∧
      runFile (readJS js) file.name x h qs = some ⟨final, h, replies, []⟩ ∧
      History h (file.start x) qs replies final ∧ Idle final ∧ replies.length = qs.length := by
  have start : Idle (file.start x) := .start (file.code.pure x .undef)
  obtain ⟨replies, final, history, last⟩ := start.total h qs
  have ran : runFile (some file) file.name x h qs = some ⟨final, h, replies, []⟩ := by
    simpa [runFile] using history.drive
  exact ⟨replies, final, by rw [pair.1]; exact ran, by rw [pair.2]; exact ran,
    history, last, drive_length history.drive⟩

def readPair (ts js : List Nat) : Option File :=
  match readTS ts, readJS js with
  | some f, some g => if f = g then some f else none
  | _, _ => none

theorem readPair_iff : readPair ts js = some file ↔ Corresponds ts js file := by
  unfold readPair Corresponds
  cases readTS ts with
  | none => simp
  | some a =>
    cases readJS js with
    | none => simp
    | some b =>
      by_cases eq : a = b
      · subst b
        simp
      · simp [eq]
        rintro rfl rfl
        exact eq rfl

theorem Corresponds.private_name (pair : Corresponds ts js file)
    {name : Ident} (hidden : name ≠ file.name) (x : Int) (h : Objects.Heap) (qs : List Request) :
    runFile (readTS ts) name x h qs = none ∧ runFile (readJS js) name x h qs = none := by
  rw [pair.1, pair.2]
  simp [runFile, hidden]

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧
    ∀ (x : Int) (h : Objects.Heap) (qs : List Request),
      ∃ replies final, runFile (readTS ts) f.name x h qs = some ⟨final, h, replies, []⟩ ∧
        runFile (readJS js) f.name x h qs = some ⟨final, h, replies, []⟩ ∧
        History h (f.start x) qs replies final ∧ Idle final ∧ replies.length = qs.length

theorem Corresponds.correct (pair : Corresponds ts js file) :
    ProgramCorrect ts js := ⟨file, pair, pair.total⟩

theorem program_iff : (readPair ts js).isSome = true ↔ ProgramCorrect ts js := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, hit⟩
    exact (readPair_iff.mp hit).correct
  · rintro ⟨f, pair, _⟩
    exact ⟨f, readPair_iff.mpr pair⟩

end ECMA.Generators
