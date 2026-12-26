import AsyncRead
import ForAwaitLaws

/- A closed export with one AsyncIterable<bigint> argument. The reader
   accepts a for-await-of loop with a const binding, nested conditionals,
   continue, break, return and throw. Each conditional arm ends in an
   explicit transfer of control. The code after the loop returns a
   closed bigint expression. The argument's type does not establish
   that iteration terminates, that accessors succeed or that the
   iterator actually produces bigints. A non-bigint item is outside
   this source fragment, with no transition into a fabricated JS error. -/
namespace ECMA.ForAwait
open Objects Source
open AsyncFunctions (Arithmetic Condition Body)
open GeneratorDelegate (Cursor doneKey valueKey)

inductive Decision where
  | more
  | leave
  | returned (n : Int)
  | raised (n : Int)
  deriving DecidableEq

inductive Statement where
  | more
  | leave
  | ret (value : Arithmetic)
  | raise (reason : Arithmetic)
  | test (condition : Condition) (yes no : Statement)
  deriving DecidableEq

def Statement.eval (env : Effect.Store) : Statement → Decision
  | .more => .more
  | .leave => .leave
  | .ret value => .returned (value.eval env)
  | .raise reason => .raised (reason.eval env)
  | .test c y n => if c.eval env then y.eval env else n.eval env

def Statement.stops : Statement → Bool
  | .more => false
  | .leave | .ret _ | .raise _ => true
  | .test _ y n => y.stops && n.stops

theorem Statement.no_continue {stmt : Statement} (stops : stmt.stops) (env : Effect.Store) :
    stmt.eval env ≠ .more := by
  induction stmt with
  | more => contradiction
  | leave | ret | raise => simp [eval]
  | test _ _ _ yes no =>
    obtain ⟨y,n⟩ := Bool.and_eq_true_iff.mp stops
    rw [eval]
    split
    · exact yes y
    · exact no n

def Decision.visit : Decision → Visit Unit
  | .more => .more ()
  | .leave => .leave ()
  | .returned n => .returned (.big n)
  | .raised n => .raised (.thrown (.big n))

structure File where
  name : Ident
  source : Ident
  item : Ident
  stmt : Statement
  fallback : Arithmetic
  deriving DecidableEq

namespace Reader

private def expression (fuel : Nat) (names : List Ident) (raw : List Item) :
    Option Arithmetic := do
  let (e, [.punct 59]) ← Scalar.parse fuel 1 raw | none
  AsyncFunctions.Reader.arithmetic names e

private def block (name : Ident) : Nat → List Item → Option Statement
  | 0, _ => none
  | fuel + 1, .word kw :: rest => do
    if kw == letters "continue" || kw == letters "break" then
      let [.punct 59] := rest | none
      return if kw == letters "continue" then .more else .leave
    if kw == letters "return" || kw == letters "throw" then
      let v ← expression fuel [name] rest
      return if kw == letters "return" then .ret v else .raise v
    _root_.guard (kw == letters "if")
    let .group 40 raw :: .group 123 yes :: tail := rest | none
    let (expr, []) ← Scalar.parse fuel 1 raw | none
    let cond ← AsyncFunctions.Reader.condition [name] expr
    let no := match tail with
      | [.word alt, .group 123 arm] => if alt == letters "else" then arm else tail
      | _ => tail
    return .test cond (← block name fuel yes) (← block name fuel no)
  | _, _ => none

private def parameter (typed : Bool) (params : List Item) : Option Ident := do
  let .word x :: rest := params | none
  _root_.guard (Effect.Reader.binding x)
  if typed then
    let [.punct 58, .word cls, .punct 60, .word ty, .punct 62] := rest | none
    _root_.guard (cls == letters "AsyncIterable" && ty == letters "bigint")
  else _root_.guard rest.isEmpty
  return x

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard (AsyncFunctions.Reader.contiguous text &&
    (text.splitOnP lineEnd).all AsyncFunctions.Reader.safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word modifier :: .word fn :: .word name :: .group 40 params :: rest ←
    group [] [] tokens | none
  _root_.guard (pub == letters "export" && modifier == letters "async" &&
    fn == letters "function" && Effect.Reader.binding name && !Effect.specName name)
  let source ← parameter typed params
  let [.group 123 raw] ← AsyncFunctions.Reader.annotation typed true rest | none
  let .word kw :: .word aw :: .group 40 header :: .group 123 stmts :: .word ret :: tail := raw | none
  _root_.guard (kw == letters "for" && aw == letters "await" && ret == letters "return")
  let [.word decl, .word item, .word ofKw, .word input] := header | none
  _root_.guard (decl == letters "const" && Effect.Reader.binding item &&
    ofKw == letters "of" && input == source && item != source)
  return ⟨name, source, item, ← block item text.length stmts, ← expression text.length [] tail⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def File.decideAt (f : File) (n : Int) :=
  f.stmt.eval (Effect.put (fun _ => 0) f.item n)

def File.visit (f : File) (_ : Unit) : Val → Visit Unit
  | .prim (.big n) => (f.decideAt n).visit
  | _ => .statement (.perform unsupported .ret) (fun _ => .leave ())

def File.finish (f : File) (_ : Unit) : Body := .ret (.big (f.fallback.eval (fun _ => 0)))

def File.body (f : File) (cfg : Config) (source : Ref) (pulls : Nat) : Body :=
  forAwait cfg source pulls () f.visit f.finish

def runFile (reading : Option File) (name : Ident) (cfg : Config)
    (source : Ref) (pulls jobs : Nat) (s : AsyncFunctions.State) :
    Option (Ref × AsyncFunctions.State) := do
  let f ← reading
  _root_.guard (name == f.name)
  AsyncFunctions.run cfg.host (f.body cfg source pulls) jobs s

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (cfg : Config)
    (source : Ref) (pulls jobs : Nat) (s : AsyncFunctions.State) :
    runFile (readTS ts) name cfg source pulls jobs s =
      runFile (readJS js) name cfg source pulls jobs s := by rw [pair.1, pair.2]

theorem Corresponds.trace (pair : Corresponds ts js f) {cfg : Config} {s t : AsyncFunctions.State}
    {source p : Ref} {pulls jobs : Nat}
    (ran : runFile (readTS ts) f.name cfg source pulls jobs s = some (p,t)) :
    runFile (readJS js) f.name cfg source pulls jobs s = some (p,t) ∧
    ∃ seen, seen.length = jobs ∧ Promises.QueueTrace cfg.host s.world seen t.world ∧
      Promises.Retains s.world t.world := by
  refine ⟨(pair.run_eq _ _ _ _ _ _).symm.trans ran, ?_⟩
  simp [runFile, pair.1, _root_.guard] at ran
  obtain ⟨seen, length, trace⟩ := AsyncFunctions.run_trace ran
  exact ⟨seen, length, trace, AsyncFunctions.trace_retains trace⟩

-- Once an item has been received, both paths of a conditional are
-- evaluated in the binding for this iteration. Break runs the fallback
-- only if close completed normally.
def File.handle (f : File) (cfg : Config) (r : Record) (n : Nat) (x : Val) :=
  (f.visit () x).exec cfg r (loop cfg r f.visit f.finish n) f.finish

theorem File.received (f : File) {cfg : Config} {s : AsyncFunctions.State} {pair : Promises.Resolver}
    {h₁ h₂ : Heap} {a b : List Objects.Event} {done : Val} {x : Ref} {item : Int} (r : Record) (n : Nat)
    (read : get cfg x doneKey s.world.heap = some ⟨h₁,.ok done,a⟩) (no : done.truth = false)
    (value : get cfg x valueKey h₁ = some ⟨h₂,.ok (.big item),b⟩) :
    AsyncFunctions.runSegment cfg.host pair (inspect cfg (f.finish ()) (f.handle cfg r n) (.ref x)) s =
      AsyncFunctions.runSegment cfg.host pair (f.handle cfg r n (.big item))
        (changed (changed s h₁ a) h₂ b) :=
  value_received _ read no value

theorem File.returns {x y : Int} (decision : f.decideAt x = .returned y)
    (cfg : Config) (r : Record) (n : Nat) :
    f.handle cfg r n (.big x) = close cfg r (.returned (.big y)) := by
  simp [File.handle, File.visit, Val.big, decision, Decision.visit, Visit.exec]

theorem File.throws {x y : Int} (decision : f.decideAt x = .raised y)
    (cfg : Config) (r : Record) (n : Nat) :
    f.handle cfg r n (.big x) = close cfg r (.raised (.thrown (.big y))) := by
  simp [File.handle, File.visit, Val.big, decision, Decision.visit, Visit.exec]

theorem File.breaks {x : Int} (decision : f.decideAt x = .leave)
    (cfg : Config) (r : Record) (n : Nat) :
    f.handle cfg r n (.big x) = (close cfg r .normal).followedBy (f.finish ()) := by
  simp [File.handle, File.visit, Val.big, decision, Decision.visit, Visit.exec]

theorem File.continues {x : Int} (decision : f.decideAt x = .more)
    (cfg : Config) (r : Record) (n : Nat) :
    f.handle cfg r n (.big x) = loop cfg r f.visit f.finish n () := by
  simp [File.handle, File.visit, Val.big, decision, Decision.visit, Visit.exec]

-- A body whose every branch stops cannot request another item.
theorem File.one_native_pull (stops : f.stmt.stops) (cfg : Config) (c : Cursor) (n m : Nat) :
    loop cfg ⟨c,false⟩ f.visit f.finish (n+1) () =
    loop cfg ⟨c,false⟩ f.visit f.finish (m+1) () := by
  let r : Record := ⟨c,false⟩
  have same : f.handle cfg r n = f.handle cfg r m := by
    funext v
    cases v with
    | ref => rfl
    | prim p =>
      cases p <;> try rfl
      case big x =>
        change f.handle cfg r n (.big x) = f.handle cfg r m (.big x)
        have no : f.decideAt x ≠ .more := Statement.no_continue stops _
        cases h : f.decideAt x with
        | more => exact (no h).elim
        | leave => rw [File.breaks h, File.breaks h]
        | returned => rw [File.returns h, File.returns h]
        | raised => rw [File.throws h, File.throws h]
  change pull cfg r n (inspect cfg (f.finish ()) (f.handle cfg r n)) =
    pull cfg r m (inspect cfg (f.finish ()) (f.handle cfg r m))
  rw [same]
  rfl

end ECMA.ForAwait
