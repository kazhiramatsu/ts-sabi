import AsyncGeneratorTotal
import GeneratorRead

/- Both readers require an exported async function* and a single
   parameter. TypeScript annotates bigint and AsyncGenerator<bigint,
   bigint, bigint>. JavaScript must supply its own type-free declaration.
   The common syntax tree preserves explicit await, yield, received
   values, branches and try/finally. Each wait resumes through the
   promise queue, even for primitive arguments. -/
namespace ECMA.AsyncGenerators
open Objects Source
open Generators (File Operand Code)

def readTS := Generators.Reader.readAs .async true
def readJS := Generators.Reader.readAs .async false

def Corresponds (ts js : List Nat) (file : File) : Prop :=
  readTS ts = some file ∧ readJS js = some file

def Body.followedBy (first second : Body) : Body :=
  first.bindExit fun
    | .normal => second
    | abrupt => .finish abrupt

def operand (x : Int) (sent : Val) (k : Val → Body) : Operand → Body
  | .bigint expr => k (.big (expr.eval x))
  | .received => k sent
  | .awaited v => operand x sent (fun a => .awaitValue a k) v

def lower (x : Int) (sent : Val) : Code → Body
  | .done => .done
  | .emit v tail => operand x sent (fun a => .yield a fun _ => lower x sent tail) v
  | .receive _ v tail => operand x sent (fun a => .yield a fun b => lower x b tail) v
  | .ret v => operand x sent Body.ret v
  | .retYield v => operand x sent (fun a => .yield a Body.ret) v
  | .raise v => operand x sent (fun a => .raise (.thrown a)) v
  | .branch test yes no tail => operand x sent (fun a =>
      (if a.truth then lower x sent yes else lower x sent no).followedBy (lower x sent tail)) test
  | .protect main cleanup tail =>
    ((lower x sent main).tryFinally (lower x sent cleanup)).followedBy (lower x sent tail)

theorem operand_closed (x : Int) (sent : Primitive.Value) (v : Operand) {k : Val → Body}
    (all : ∀ a, ClosedBody (k (.prim a))) : ClosedBody (operand x (.prim sent) k v) := by
  induction v generalizing k with
  | bigint | received => exact all _
  | awaited v ih => exact ih (k := fun a => .awaitValue a k) (fun a => .wait (all a))

theorem ClosedBody.followedBy {b c : Body} (live : ClosedBody b) (tail : ClosedBody c) :
    ClosedBody (b.followedBy c) := by
  refine live.bindExit ?_
  intro e
  cases e with
  | normal => exact tail
  | returned | raised => exact .finish

theorem lower_closed (x : Int) (sent : Primitive.Value) (code : Code) :
    ClosedBody (lower x (.prim sent) code) := by
  induction code generalizing sent with
  | done => exact .finish
  | emit _ _ ih =>
    rw [lower]
    exact operand_closed _ _ _ (fun a => .yield a fun _ => ih sent)
  | receive _ _ _ ih =>
    rw [lower]
    exact operand_closed _ _ _ (fun a => .yield a ih)
  | ret =>
    rw [lower]
    exact operand_closed _ _ _ ClosedBody.ret
  | retYield =>
    rw [lower]
    exact operand_closed _ _ _ (fun a => .yield a ClosedBody.ret)
  | raise =>
    rw [lower]
    exact operand_closed _ _ _ (fun _ => .finish)
  | branch _ _ _ _ y n rest =>
    rw [lower]
    refine operand_closed _ _ _ ?_
    intro a
    split
    · exact (y sent).followedBy (rest sent)
    · exact (n sent).followedBy (rest sent)
  | protect _ _ _ main cleanup rest =>
    exact ((main sent).tryFinally (cleanup sent)).followedBy (rest sent)

def runFile (reading : Option File) (name : Ident) (x : Int) (cmds : List Command)
    (host : Promises.Host := {}) (first : Ref := 1) (world : Promises.State := {}) :
    Option State := do
  let file ← reading
  _root_.guard (name == file.name)
  run host cmds (start (lower x .undef file.code) first world)

variable {ts js : List Nat} {file : File}

-- Equality of the full observable runs is independent of how promises
-- are scheduled, whether requests contain references or whether an
-- external job or callback is supported by the model.
theorem Corresponds.run_eq (pair : Corresponds ts js file) (name : Ident) (x : Int)
    (cmds : List Command) (host : Promises.Host) (first : Ref) (world : Promises.State) :
    runFile (readTS ts) name x cmds host first world =
      runFile (readJS js) name x cmds host first world := by
  rw [pair.1, pair.2]

theorem Corresponds.safe (pair : Corresponds ts js file) {x : Int} {cmds : List Command}
    {host : Promises.Host} {first : Ref} {world : Promises.State} {t : State}
    (ran : runFile (readTS ts) file.name x cmds host first world = some t) :
    runFile (readJS js) file.name x cmds host first world = some t ∧
    t.history.map (fun x => x.entry.request) ++ t.phase.queue.map Entry.request = requests cmds ∧
    t.refs.Nodup ∧ ∀ x ∈ t.history, x.Delivered t.world := by
  refine ⟨by rw [← pair.run_eq]; exact ran, ?_⟩
  rw [pair.1] at ran
  simp [runFile, _root_.guard] at ran
  exact ⟨run_order ran, run_distinct ran, run_delivered ran⟩

-- For primitive requests both executions settle every request after
-- finitely many jobs, including when return or throw interrupts a yield.
theorem Corresponds.total (pair : Corresponds ts js file) (x : Int) {cmds : List Command}
    (basic : Closed.Basic cmds) :
    ∃ actual n t, Closed.Schedule (start (lower x .undef file.code) 1) cmds actual n t ∧
      runFile (readTS ts) file.name x (actual ++ List.replicate n .job) = some t ∧
      runFile (readJS js) file.name x (actual ++ List.replicate n .job) = some t ∧
      Closed.Completed cmds t := by
  obtain ⟨actual,n,t,schedule,done⟩ := Closed.total (lower_closed x .undef file.code) 1 basic
  have ran : runFile (some file) file.name x (actual ++ List.replicate n .job) = some t := by
    simpa [runFile, _root_.guard, Objects.Val.undef] using schedule.whole
  exact ⟨actual,n,t,schedule, by rw [pair.1]; exact ran, by rw [pair.2]; exact ran, done⟩

def readPair (ts js : List Nat) : Option File := do
  let source ← readTS ts
  let target ← readJS js
  if source = target then some source else none

theorem readPair_iff : readPair ts js = some file ↔ Corresponds ts js file := by
  constructor
  · intro accepted
    obtain ⟨f, source, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨g, target, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst g
      cases rest
      exact ⟨source, target⟩
    · contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

theorem Corresponds.private_name (pair : Corresponds ts js file)
    {name : Ident} (hidden : name ≠ file.name) (x : Int) (cmds : List Command)
    (host : Promises.Host) (first : Ref) (world : Promises.State) :
    runFile (readTS ts) name x cmds host first world = none ∧
      runFile (readJS js) name x cmds host first world = none := by
  rw [pair.1, pair.2]
  simp [runFile, hidden, _root_.guard]

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧
    (∀ name x cmds host first world,
      runFile (readTS ts) name x cmds host first world =
        runFile (readJS js) name x cmds host first world) ∧
    (∀ (x : Int) (cmds : List Command), Closed.Basic cmds →
      ∃ actual n t, Closed.Schedule (start (lower x .undef f.code) 1) cmds actual n t ∧
        runFile (readTS ts) f.name x (actual ++ List.replicate n .job) = some t ∧
        runFile (readJS js) f.name x (actual ++ List.replicate n .job) = some t ∧
        Closed.Completed cmds t)

theorem Corresponds.correct (pair : Corresponds ts js file) : ProgramCorrect ts js :=
  ⟨file, pair, pair.run_eq, fun x _ => pair.total x⟩

theorem program_iff : (readPair ts js).isSome = true ↔ ProgramCorrect ts js := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, hit⟩
    exact (readPair_iff.mp hit).correct
  · rintro ⟨f, pair, _⟩
    exact ⟨f, readPair_iff.mpr pair⟩

end ECMA.AsyncGenerators
