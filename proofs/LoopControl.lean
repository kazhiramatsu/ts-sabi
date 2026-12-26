import AsyncCode

/- Control flow of strict bigint functions. The loop driver is parametric
   in the store and body. It consumes only jumps targeting this loop.
   The first state of a do-while is produced by an unconditional body
   execution. A for-update runs after normal or caught continue completion.
   No finite iteration limit enters Runs or its termination theorem. -/
namespace ECMA.Loops
open AsyncFunctions

inductive Flow where
  | normal
  | brk (target : Option Ident)
  | cont (target : Option Ident)
  | returned (result : Int)
  | raised (exception : Int)
  deriving DecidableEq

structure Completion (σ : Type) where
  state : σ
  flow : Flow
  deriving DecidableEq

variable {σ : Type}

def Completion.follow (c : Completion σ) (tail : σ → Completion σ) : Completion σ :=
  match c.flow with
  | .normal => tail c.state
  | _ => c

-- The state left by finally is retained in both cases. Its control
-- transfer replaces the pending one precisely when it is abrupt.
def Completion.cleanup (pending after : Completion σ) : Completion σ :=
  match after.flow with
  | .normal => ⟨after.state, pending.flow⟩
  | _ => after

def catches (label target : Option Ident) := target.isNone || target == label

def Completion.catchBreak (c : Completion σ) (label : Option Ident) : Completion σ :=
  match c.flow with
  | .brk target => if catches label target then ⟨c.state, .normal⟩ else c
  | _ => c

inductive Next (σ : Type) where
  | more (state : σ)
  | done (result : Completion σ)
  deriving DecidableEq

def route (label : Option Ident) (update : σ → σ) (c : Completion σ) : Next σ :=
  match c.flow with
  | .normal => .more (update c.state)
  | .cont target => if catches label target then .more (update c.state) else .done c
  | _ => .done (c.catchBreak label)

theorem route_cont (label : Option Ident) (update : σ → σ) (s : σ)
    (target : Option Ident) (localJump : target = none ∨ target = label) :
    route label update ⟨s, .cont target⟩ = .more (update s) := by
  rcases localJump with rfl | rfl <;> simp [route, catches]

theorem route_break (label : Option Ident) (update : σ → σ) (s : σ)
    (target : Option Ident) (localJump : target = none ∨ target = label) :
    route label update ⟨s, .brk target⟩ = .done ⟨s, .normal⟩ := by
  rcases localJump with rfl | rfl <;> simp [route, Completion.catchBreak, catches]

theorem route_outer (label : Option Ident) (update : σ → σ) (s : σ)
    (outer : Ident) (different : some outer ≠ label) :
    route label update ⟨s, .cont (some outer)⟩ = .done ⟨s, .cont (some outer)⟩ ∧
    route label update ⟨s, .brk (some outer)⟩ = .done ⟨s, .brk (some outer)⟩ := by
  simp [route, Completion.catchBreak, catches, different]

inductive Runs (step : σ → Next σ) : Next σ → Completion σ → Prop where
  | done (out) : Runs step (.done out) out
  | more {s out} : Runs step (step s) out → Runs step (.more s) out

def runFor (step : σ → Next σ) : Nat → Next σ → Option (Completion σ)
  | _, .done out => some out
  | 0, .more _ => none
  | n + 1, .more s => runFor step n (step s)

section Driver
variable {step : σ → Next σ} {start : Next σ} {c d : Completion σ}

theorem Runs.unique (left : Runs step start c) (right : Runs step start d) : c = d := by
  induction left with
  | done => cases right; rfl
  | more _ ih => cases right with | more tail => exact ih tail

theorem Runs.finite (ran : Runs step start c) : ∃ n, runFor step n start = some c := by
  induction ran with
  | done => exact ⟨0, rfl⟩
  | more _ ih =>
    obtain ⟨n, ok⟩ := ih
    exact ⟨n + 1, ok⟩

theorem runFor_sound {n : Nat} (observed : runFor step n start = some c) :
    Runs step start c := by
  induction n generalizing start with
  | zero =>
    cases start with
    | done => cases observed; exact .done _
    | more => contradiction
  | succ n ih =>
    cases start with
    | done => cases observed; exact .done _
    | more => exact .more (ih observed)

theorem runs_iff : Runs step start c ↔ ∃ n, runFor step n start = some c :=
  ⟨Runs.finite, fun ⟨_, observed⟩ => runFor_sound observed⟩

def Next.good (keep : σ → Prop) (finish : Completion σ → Prop) : Next σ → Prop
  | .more s => keep s
  | .done out => finish out

-- A negative distance after the final update is harmless. The old
-- distance must be positive on every transition to another guard test.
def Decreases (rank : σ → Int) (before after : σ) : Prop :=
  0 < rank before ∧ rank after < rank before

theorem terminates {keep : σ → Prop} {finish : Completion σ → Prop} (rank : σ → Int)
    (initial : start.good keep finish)
    (advance : ∀ s, keep s →
      (step s).good (fun t => keep t ∧ Decreases rank s t) finish) :
    ∃ out, Runs step start out ∧ finish out := by
  suffices progress : ∀ n : Nat, ∀ s, (rank s).toNat = n → keep s →
      ∃ out, Runs step (.more s) out ∧ finish out by
    cases start with
    | done out => exact ⟨out, .done _, initial⟩
    | more s => exact progress _ s rfl initial
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s size invariant
    have next := advance s invariant
    cases h : step s with
    | done out =>
      rw [h] at next
      exact ⟨out, .more (by rw [h]; exact .done out), next⟩
    | more t =>
      rw [h] at next
      obtain ⟨ok, pos, less⟩ := next
      have smaller : (rank t).toNat < n := by omega
      obtain ⟨out, ran, valid⟩ := ih _ smaller t rfl ok
      exact ⟨out, .more (by rw [h]; exact ran), valid⟩

end Driver

-- The concrete fragment has one immutable parameter and up to two
-- mutable lexical bindings. An absent second name is the unspellable [].
structure Layout where
  input : Ident
  first : Ident
  second : Ident
  catches : List (Ident × Int) := []
  deriving DecidableEq

structure State where
  input : Int
  first : Int
  second : Int
  deriving DecidableEq

def Layout.env (frame : Layout) (s : State) : Effect.Store :=
  frame.catches.foldr (fun (k, v) env => Effect.put env k v)
    (Effect.put (Effect.put (Effect.put (fun _ => 0) frame.input s.input)
      frame.first s.first) frame.second s.second)

-- A catch parameter is immutable in this fragment. Its lexical binding
-- is discarded on any exit from the handler. The outer store persists.
def Layout.handler (frame : Layout) (param : Option Ident) (v : Int) : Layout :=
  match param with
  | none => frame
  | some id => { frame with catches := (id, v) :: frame.catches }

inductive Slot where
  | first | second
  deriving DecidableEq

structure Update where
  slot : Slot
  rhs : Arithmetic
  deriving DecidableEq

def Update.apply (frame : Layout) (s : State) (u : Update) : State :=
  let v := u.rhs.eval (frame.env s)
  match u.slot with
  | .first => { s with first := v }
  | .second => { s with second := v }

mutual
inductive Block where
  | done
  | update (u : Update)
  | jump (j : Flow)
  | ret (e : Arithmetic)
  | raise (e : Arithmetic)
  | branch (test : Condition) (yes no : Block)
  | seq (head tail : Block)
  | protect (body cleanup : Block)
  | handle (body : Block) (param : Option Ident) (handler : Block)
  | switchOn (expr : Arithmetic) (arms : Cases)
  deriving DecidableEq
inductive Cases where
  | stop
  | arm (key : Option Arithmetic) (body : Block) (rest : Cases)
  deriving DecidableEq
end

-- Search across the default clause. The first matching case wins.
-- With no match, start at the default or, if absent, past the last arm.
def Cases.find (env : Effect.Store) (target : Int) : Cases → Option Nat
  | .stop => none
  | .arm none _ rest => (rest.find env target).map Nat.succ
  | .arm (some key) _ rest =>
    if key.eval env = target then some 0 else (rest.find env target).map Nat.succ

def Cases.fallback : Cases → Nat
  | .stop | .arm none _ _ => 0
  | .arm (some _) _ rest => rest.fallback + 1

def Cases.start (env : Effect.Store) (target : Int) (arms : Cases) : Nat :=
  (arms.find env target).getD arms.fallback

-- The verification condition branches on exactly the comparisons
-- needed for selection. It never reevaluates tests during fall-through.
def Cases.select (env : Effect.Store) (target : Int) (other : Prop)
    (branch : Nat → Prop) : Cases → Prop
  | .stop => other
  | .arm none _ rest => rest.select env target other (fun i => branch (i + 1))
  | .arm (some key) _ rest =>
    (key.eval env = target → branch 0) ∧
    (key.eval env ≠ target → rest.select env target other (fun i => branch (i + 1)))

theorem Cases.select_iff (arms : Cases) (env : Effect.Store) (target : Int)
    (other : Prop) (branch : Nat → Prop) :
    arms.select env target other branch ↔
      match arms.find env target with
      | some i => branch i
      | none => other := by
  cases arms with
  | stop => rfl
  | arm key _ rest =>
    have ih := rest.select_iff env target other (fun i => branch (i + 1))
    cases key with
    | none =>
      rw [select, ih, find]
      cases rest.find env target <;> rfl
    | some expr =>
      rw [select, ih, find]
      by_cases h : expr.eval env = target
      · simp [h]
      · cases rest.find env target <;> simp [h]

def Cases.selection (env : Effect.Store) (target : Int) (branch : Nat → Prop)
    (arms : Cases) : Prop :=
  arms.select env target (branch arms.fallback) branch

theorem Cases.selection_iff (arms : Cases) (env : Effect.Store) (target : Int)
    (branch : Nat → Prop) :
    arms.selection env target branch ↔ branch (arms.start env target) := by
  rw [selection, select_iff, start]
  cases arms.find env target <;> rfl

mutual
def Block.exec (frame : Layout) (s : State) : Block → Completion State
  | .done => ⟨s, .normal⟩
  | .update u => ⟨u.apply frame s, .normal⟩
  | .jump j => ⟨s, j⟩
  | .ret e => ⟨s, .returned (e.eval (frame.env s))⟩
  | .raise e => ⟨s, .raised (e.eval (frame.env s))⟩
  | .branch test yes no =>
    if test.eval (frame.env s) then yes.exec frame s else no.exec frame s
  | .seq head tail => (head.exec frame s).follow fun t => tail.exec frame t
  | .protect body cleanup =>
    let pending := body.exec frame s
    pending.cleanup (cleanup.exec frame pending.state)
  | .handle body param handler =>
    let prior := body.exec frame s
    match prior.flow with
    | .raised v => handler.exec (frame.handler param v) prior.state
    | _ => prior
  | .switchOn expr arms =>
    let env := frame.env s
    let start := arms.start env (expr.eval env)
    (arms.exec frame s start).catchBreak none

-- A zero offset means fall-through is active. Only a normal statement
-- completion can enter the next clause with the updated store.
def Cases.exec (frame : Layout) (s : State) (skip : Nat) : Cases → Completion State
  | .stop => ⟨s, .normal⟩
  | .arm _ body rest =>
    match skip with
    | 0 => (body.exec frame s).follow fun t => rest.exec frame t 0
    | n + 1 => rest.exec frame s n
end

mutual
-- A compositional verification condition keeps branch hypotheses in
-- scope even when different paths break, continue or return early.
def Block.requires (frame : Layout) (s : State)
    (post : Completion State → Prop) : Block → Prop
  | .done => post ⟨s, .normal⟩
  | .update u => post ⟨u.apply frame s, .normal⟩
  | .jump j => post ⟨s, j⟩
  | .ret e => post ⟨s, .returned (e.eval (frame.env s))⟩
  | .raise e => post ⟨s, .raised (e.eval (frame.env s))⟩
  | .branch test yes no =>
    (test.eval (frame.env s) = true → yes.requires frame s post) ∧
    (test.eval (frame.env s) = false → no.requires frame s post)
  | .seq head tail =>
    head.requires frame s (fun c => match c.flow with
      | .normal => tail.requires frame c.state post
      | _ => post c)
  | .protect body cleanup =>
    body.requires frame s (fun c =>
      cleanup.requires frame c.state (fun after => post (c.cleanup after)))
  | .handle body param handler =>
    body.requires frame s (fun prior => match prior.flow with
      | .raised v => handler.requires (frame.handler param v) prior.state post
      | _ => post prior)
  | .switchOn expr arms =>
    let env := frame.env s
    arms.selection env (expr.eval env)
      (fun n => arms.requires frame s n (fun c => post (c.catchBreak none)))

def Cases.requires (frame : Layout) (s : State) (skip : Nat)
    (post : Completion State → Prop) : Cases → Prop
  | .stop => post ⟨s, .normal⟩
  | .arm _ body rest =>
    match skip with
    | 0 => body.requires frame s (fun c => match c.flow with
      | .normal => rest.requires frame c.state 0 post
      | _ => post c)
    | n + 1 => rest.requires frame s n post
end

mutual
theorem Block.requires_iff (b : Block) (frame : Layout) (s : State)
    (post : Completion State → Prop) :
    b.requires frame s post ↔ post (b.exec frame s) := by
  cases b with
  | done | update | jump | ret | raise => rfl
  | branch test yes no =>
    rw [Block.requires, Block.exec, yes.requires_iff frame s post, no.requires_iff frame s post]
    cases test.eval (frame.env s) <;> simp
  | seq head tail =>
    rw [Block.requires, Block.exec, head.requires_iff]
    cases head.exec frame s with
    | mk t j =>
      have later := tail.requires_iff frame t post
      cases j <;> simp [Completion.follow, later]
  | protect body cleanup =>
    rw [Block.requires, Block.exec, body.requires_iff]
    exact cleanup.requires_iff _ _ _
  | handle body param handler =>
    rw [Block.requires, Block.exec, body.requires_iff]
    cases body.exec frame s with
    | mk t j =>
      cases j with
      | raised v => exact handler.requires_iff _ _ _
      | _ => rfl
  | switchOn expr arms =>
    simp only [Block.requires, Block.exec, Cases.selection_iff]
    exact arms.requires_iff _ _ _ _

theorem Cases.requires_iff (arms : Cases) (frame : Layout) (s : State) (skip : Nat)
    (post : Completion State → Prop) :
    arms.requires frame s skip post ↔ post (arms.exec frame s skip) := by
  cases arms with
  | stop => rfl
  | arm key body rest =>
    cases skip with
    | succ n => exact rest.requires_iff frame s n post
    | zero =>
      simp only [Cases.requires, Cases.exec]
      rw [body.requires_iff]
      cases body.exec frame s with
      | mk t j =>
        have later := rest.requires_iff frame t 0 post
        cases j <;> simp [Completion.follow, later]
end

inductive Form where
  | once | whileLoop | doLoop | forLoop (declared : Bool)
  deriving DecidableEq

structure Loop where
  frame : Layout
  firstInit : Arithmetic
  secondInit : Arithmetic
  form : Form
  label : Option Ident
  test : Condition
  body : Block
  increment : Option Update
  result : Arithmetic
  deriving DecidableEq

def Loop.setup (l : Loop) (x : Int) : State :=
  let s : State := ⟨x, 0, 0⟩
  let t := { s with first := l.firstInit.eval (l.frame.env s) }
  { t with second := l.secondInit.eval (l.frame.env t) }

def Loop.update (l : Loop) (s : State) : State :=
  match l.increment with
  | none => s
  | some u => u.apply l.frame s

def Loop.round (l : Loop) (s : State) : Next State :=
  route l.label l.update (l.body.exec l.frame s)

def Loop.enter (l : Loop) (x : Int) : Next State :=
  match l.form with
  | .once => .done (l.body.exec l.frame (l.setup x))
  | .doLoop => l.round (l.setup x)
  | _ => .more (l.setup x)

def Loop.step (l : Loop) (s : State) : Next State :=
  if l.test.eval (l.frame.env s) then l.round s else .done ⟨s, .normal⟩

def Loop.resultOf (l : Loop) (out : Completion State) : Option Int :=
  match out.flow with
  | .normal =>
    match l.form with
    | .once => none
    | _ => some (l.result.eval (l.frame.env out.state))
  | .returned y => some y
  | _ => none

-- Infer a candidate distance from the guard. Its validity is always
-- proved at every reachable continuation, including a labelled jump.
def distance (env : Effect.Store) : Condition → Int
  | .compare op lhs rhs =>
    let l := lhs.eval env
    let r := rhs.eval env
    match op with
    | .lt => r - l
    | .le => r - l + 1
    | .gt => l - r
    | .ge => l - r + 1
    | .ne => Int.ofNat (l - r).natAbs
    | .eq => if l = r then 1 else 0
  | .and first _ => distance env first
  | _ => 0

def Loop.rank (l : Loop) (s : State) := distance (l.frame.env s) l.test

variable (l : Loop) (keep : State → Prop) (finish : Completion State → Prop)

def Loop.roundVC (s : State) : Prop :=
  l.body.requires l.frame s (fun out => (route l.label l.update out).good keep finish)

theorem Loop.roundVC_iff (s : State) :
    l.roundVC keep finish s ↔ (l.round s).good keep finish :=
  Block.requires_iff _ _ _ _

def Loop.entryVC (x : Int) : Prop :=
  match l.form with
  | .once => l.body.requires l.frame (l.setup x) finish
  | .doLoop => l.roundVC keep finish (l.setup x)
  | _ => keep (l.setup x)

theorem Loop.entryVC_iff (x : Int) :
    l.entryVC keep finish x ↔ (l.enter x).good keep finish := by
  unfold entryVC enter
  cases l.form with
  | once => exact l.body.requires_iff _ _ _
  | doLoop => exact l.roundVC_iff keep finish _
  | whileLoop | forLoop => rfl

def Loop.stepVC (s : State) : Prop :=
  (l.test.eval (l.frame.env s) = true →
    l.roundVC (fun t => keep t ∧ Decreases l.rank s t) finish s) ∧
  (l.test.eval (l.frame.env s) = false → finish ⟨s, .normal⟩)

theorem Loop.stepVC_iff (s : State) :
    l.stepVC keep finish s ↔
      (l.step s).good (fun t => keep t ∧ Decreases l.rank s t) finish := by
  simp only [stepVC, step, roundVC_iff]
  cases l.test.eval (l.frame.env s) <;> simp [Next.good]

theorem Loop.total (x : Int) (initial : l.entryVC keep finish x)
    (advance : ∀ s, keep s → l.stepVC keep finish s) :
    ∃ out, Runs l.step (l.enter x) out ∧ finish out :=
  terminates l.rank ((l.entryVC_iff keep finish _).mp initial)
    fun s h => (l.stepVC_iff keep finish _).mp (advance s h)

end ECMA.Loops
