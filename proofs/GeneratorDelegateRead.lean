import GeneratorDelegateHistory

/- One synchronous generator receiving an ordinary iterable. Each
   yield* obtains a fresh iterator record from that parameter. Named
   bindings hold the normal completion value of the expression and
   may be tested or forwarded without coercion. Other exits propagate
   through catch and finally. No extra read of the value property is
   made when the delegated iterator returns an unfinished result. -/
namespace ECMA.GeneratorDelegate
open Objects Source
open Generators (Exit)

inductive Operand where
  | big (n : Int)
  | captured (name : Ident)
  deriving DecidableEq

abbrev Locals := Ident → Val

def Operand.eval (env : Locals) : Operand → Val
  | .big n => .big n
  | .captured x => env x

def bindResult (env : Locals) : Option Ident → Val → Locals
  | none, _ => env
  | some name, value => fun x => if x = name then value else env x

inductive Code where
  | done
  | emit (v : Operand) (tail : Code)
  | delegate (name : Option Ident) (tail : Code)
  | ret (v : Operand)
  | retYield (v : Operand)
  | retStar
  | raise (v : Operand)
  | branch (test : Operand) (yes no tail : Code)
  | handle (main handler tail : Code)
  | protect (main cleanup tail : Code)
  deriving DecidableEq

def Code.delegates : Code → Bool
  | .retStar | .delegate _ _ => true
  | .emit _ tail => tail.delegates
  | .branch _ a b tail | .handle a b tail | .protect a b tail =>
    a.delegates || b.delegates || tail.delegates
  | _ => false

def Code.exits : Code → Bool
  | .done => false
  | .emit _ tail | .delegate _ tail => tail.exits
  | .branch _ a b tail | .handle a b tail => a.exits && b.exits || tail.exits
  | .protect a b tail => a.exits || b.exits || tail.exits
  | _ => true

def Body.followedBy (b tail : Body) := b.bindExit fun
  | .normal => tail
  | abrupt => .finish abrupt

def Code.lower (source : Ref) (env : Locals) : Code → Body
  | .done => .finish .normal
  | .emit v tail =>
    (Body.lift (.yield (v.eval env) fun _ => .done)).followedBy (tail.lower source env)
  | .delegate name tail =>
    .yieldStar source fun result => tail.lower source (bindResult env name result)
  | .ret v => .finish (.returned (v.eval env))
  | .retYield v => .lift (.yield (v.eval env) .ret)
  | .retStar => .yieldStar source fun result => .finish (.returned result)
  | .raise v => .finish (.raised (.thrown (v.eval env)))
  | .branch test yes no tail =>
    (if (test.eval env).truth then yes.lower source env else no.lower source env).followedBy
      (tail.lower source env)
  | .handle main handler tail =>
    ((main.lower source env).tryCatch (fun _ => handler.lower source env)).followedBy
      (tail.lower source env)
  | .protect main cleanup tail =>
    ((main.lower source env).tryFinally (cleanup.lower source env)).followedBy
      (tail.lower source env)

theorem Scoped.followedBy {b tail : Body} {source : Ref} (body : Scoped source b)
    (rest : Scoped source tail) : Scoped source (b.followedBy tail) := by
  refine body.bindExit ?_
  intro e
  cases e with
  | normal => exact rest
  | returned | raised => exact .finish

theorem Code.scoped (code : Code) (source : Ref) (env : Locals) :
    Scoped source (code.lower source env) := by
  induction code generalizing env with
  | done | ret | raise => exact .finish
  | retStar => exact .yieldStar (fun _ => .finish)
  | delegate _ _ tail => exact .yieldStar (fun _ => tail _)
  | retYield => exact .plain (.yield _ (fun _ => .finish)) (fun _ => .finish)
  | emit _ _ tail =>
    exact Scoped.followedBy (.plain (.yield _ (fun _ => .finish)) (fun _ => .finish)) (tail env)
  | branch _ _ _ _ yes no tail =>
    rw [Code.lower]
    split
    · exact (yes env).followedBy (tail env)
    · exact (no env).followedBy (tail env)
  | handle _ _ _ main handler tail =>
    exact ((main env).tryCatch (fun _ => handler env)).followedBy (tail env)
  | protect _ _ _ main cleanup tail =>
    exact ((main env).tryFinally (cleanup env)).followedBy (tail env)

structure File where
  name : Ident
  param : Ident
  code : Code
  deriving DecidableEq

def File.start (f : File) (source : Ref) : State :=
  .suspendedStart (f.code.lower source (fun _ => .undef))

namespace Reader

private def safeLine (line : List Nat) : Bool :=
  match (lex line).bind List.getLast? with
  | some (.word w) => !(["yield","throw","return"].any fun kw => w == letters kw)
  | _ => true

private def clean : Token → Bool
  | .word w =>
    !numberHead w || w == letters "0n" ||
      (w.head? != some 48 && w.getLast? == some 110 && w.dropLast.all decimalDigit)
  | _ => true

private def operand (names : List Ident) (fuel : Nat) (raw : List Item) :
    Option (Operand × List Item) := do
  let (e, rest) ← Scalar.parse fuel 1 raw
  match e.ungroup with
  | .var x => do _root_.guard (names.contains x); return (.captured x, rest)
  | .big n => return (.big n, rest)
  | .neg e => do
    let .big n := e.ungroup | none
    return (.big (-n), rest)
  | _ => none

private def star (param : Ident) (items : List Item) : Option (List Item) := do
  let .punct 42 :: .word source :: .punct 59 :: rest := items | none
  _root_.guard (source == param)
  return rest

private def block (param : Ident) : Nat → List Ident → List Item → Option Code
  | 0, _, _ => none
  | _ + 1, _, [] => some .done
  | fuel + 1, names, .word kw :: rest => do
    if kw == letters "yield" then
      if rest.head?.any (Item.atCode 42) then
        return .delegate none (← block param fuel names (← star param rest))
      let (v, .punct 59 :: tail) ← operand names fuel rest | none
      return .emit v (← block param fuel names tail)
    if kw == letters "const" then
      let .word name :: .punct 61 :: .word y :: items := rest | none
      _root_.guard (Effect.Reader.binding name && name != param && !names.contains name &&
        y == letters "yield")
      return .delegate (some name) (← block param fuel (name :: names) (← star param items))
    if kw == letters "return" then
      if rest.head?.any (Item.named "yield") then
        if rest.tail.head?.any (Item.atCode 42) then
          let [] ← star param rest.tail | none
          return .retStar
        let (v, [.punct 59]) ← operand names fuel rest.tail | none
        return .retYield v
      let (v, [.punct 59]) ← operand names fuel rest | none
      return .ret v
    if kw == letters "throw" then
      let (v, [.punct 59]) ← operand names fuel rest | none
      return .raise v
    if kw == letters "if" then
      let .group 40 raw :: .group 123 yes :: items := rest | none
      let (test, []) ← operand names fuel raw | none
      let (no, tail) := match items with
        | .word alt :: .group 123 no :: tail =>
          if alt == letters "else" then (no, tail) else ([], items)
        | _ => ([], items)
      return .branch test (← block param fuel names yes) (← block param fuel names no)
        (← block param fuel names tail)
    _root_.guard (kw == letters "try")
    let .group 123 body :: .word tag :: .group 123 arm :: tail := rest | none
    let main ← block param fuel names body
    let handler ← block param fuel names arm
    if tag == letters "catch" then
      if tail.head?.any (Item.named "finally") then
        let .word _ :: .group 123 cleanup :: more := tail | none
        return .protect (.handle main handler .done) (← block param fuel names cleanup)
          (← block param fuel names more)
      return .handle main handler (← block param fuel names tail)
    _root_.guard (tag == letters "finally")
    return .protect main handler (← block param fuel names tail)
  | _, _, _ => none

private def signature (typed : Bool) (params tail : List Item) : Option (Ident × List Item) := do
  if typed then
    let [.word x, .punct 58, .word iter, .punct 60, .word a, .punct 44, .word b,
      .punct 44, .word c, .punct 62] := params | none
    let [.punct 58, .word gen, .punct 60, .word y, .punct 44, .word r,
      .punct 44, .word n, .punct 62, .group 123 body] := tail | none
    _root_.guard (iter == letters "Iterable" && gen == letters "Generator" &&
      [a,b,c,y,r,n].all (· == letters "bigint"))
    return (x,body)
  let [.word x] := params | none
  let [.group 123 body] := tail | none
  return (x,body)

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard ((text.splitOnP lineEnd).all safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all clean)
  let .word pub :: .word fn :: .punct 42 :: .word name :: .group 40 params :: tail ←
    group [] [] tokens | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name)
  let (param, body) ← signature typed params tail
  _root_.guard (Effect.Reader.binding param)
  let code ← block param (text.length + 1) [] body
  _root_.guard (code.exits && code.delegates)
  return ⟨name,param,code⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def runFile (reading : Option File) (name : Ident) (host : Host) (source : Ref)
    (h : Objects.Heap) (qs : List Generators.Request) : Option Batch := do
  let file ← reading
  _root_.guard (name == file.name)
  drive host (file.start source) h qs

variable {ts js : List Nat} {file : File}

theorem readPair_iff : readPair ts js = some file ↔ Corresponds ts js file := by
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

theorem Corresponds.run_eq (pair : Corresponds ts js file) (name : Ident) (host : Host)
    (source : Ref) (h : Objects.Heap) (qs : List Generators.Request) :
    runFile (readTS ts) name host source h qs = runFile (readJS js) name host source h qs := by
  rw [pair.1, pair.2]

theorem Corresponds.history (pair : Corresponds ts js file) (host : Host) (source : Ref)
    (h : Objects.Heap) (qs : List Generators.Request) (batch : Batch) :
    runFile (readJS js) file.name host source h qs = some batch ↔
    History host (file.start source) h qs batch := by
  rw [pair.2]
  simpa [runFile, _root_.guard] using
    (drive_iff (host := host) (s := file.start source) (h := h) (ks := qs) (batch := batch) (by nofun))

theorem Corresponds.total (pair : Corresponds ts js file) {d : Domain} {host : Host}
    {source : Ref} {h : Objects.Heap} (protocol : Protocol d host source)
    (valid : d.heap h) (qs : List Generators.Request) :
    ∃ batch, runFile (readTS ts) file.name host source h qs = some batch ∧
      runFile (readJS js) file.name host source h qs = some batch ∧
      History host (file.start source) h qs batch ∧ d.heap batch.heap ∧
      Ready d source batch.state ∧ batch.replies.length = qs.length := by
  have ready : Ready d source (file.start source) := .start (file.code.scoped _ _)
  obtain ⟨batch, history, kept, last⟩ := ready.total protocol valid qs
  have actual := (pair.history host source h qs batch).mpr history
  exact ⟨batch, (pair.run_eq _ _ _ _ _).trans actual, actual, history, kept, last, history.length⟩

theorem Corresponds.relay (pair : Corresponds ts js file) (value : Val) (qs : List Generators.Request) :
    ∃ batch, runFile (readTS ts) file.name Relay.host 1 (Relay.heap value) qs = some batch ∧
      runFile (readJS js) file.name Relay.host 1 (Relay.heap value) qs = some batch ∧
      History Relay.host (file.start 1) (Relay.heap value) qs batch ∧
      batch.heap = Relay.heap value ∧ batch.replies.length = qs.length := by
  obtain ⟨batch, a, b, history, kept, _, count⟩ := pair.total (Relay.protocol value)
    (h := Relay.heap value) rfl qs
  exact ⟨batch,a,b,history,kept,count⟩

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ file, Corresponds ts js file ∧
    (∀ name host source heap requests, runFile (readTS ts) name host source heap requests =
      runFile (readJS js) name host source heap requests) ∧
    (∀ d host source h, Protocol d host source → d.heap h → ∀ qs,
      ∃ batch, runFile (readTS ts) file.name host source h qs = some batch ∧
        runFile (readJS js) file.name host source h qs = some batch ∧
        History host (file.start source) h qs batch ∧ d.heap batch.heap ∧
        Ready d source batch.state ∧ batch.replies.length = qs.length)

theorem Corresponds.correct (pair : Corresponds ts js file) : ProgramCorrect ts js :=
  ⟨file, pair, pair.run_eq, fun _ _ _ _ => pair.total⟩

theorem verify (parsed : readPair ts js = some file) : ProgramCorrect ts js :=
  (readPair_iff.mp parsed).correct

theorem program_iff : (readPair ts js).isSome = true ↔ ProgramCorrect ts js := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, parsed⟩
    exact verify parsed
  · rintro ⟨f, pair, _⟩
    exact ⟨f, readPair_iff.mpr pair⟩

end ECMA.GeneratorDelegate
