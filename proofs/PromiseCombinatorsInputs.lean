import PromiseCombinatorsLaws

/- Closed, already settled inputs of the four standard combinators.
   Evaluate a dense literal left to right, creating the explicit native
   promises first. Unwrapped bigint values remain primitives until the
   combinator calls PromiseResolve in install. The source promises use
   references 1 through n. All result and temporary objects are above
   that interval. No side-effectful iterator, then or species overrides. -/
namespace ECMA.Promises.Combinators.Source
open Objects

inductive Input where
  | plain (n : Int)
  | resolve (n : Int)
  | reject (n : Int)
  deriving DecidableEq

def Input.number : Input → Int
  | .plain n | .resolve n | .reject n => n

def Input.out : Input → Outcome
  | .plain n | .resolve n => .ok (.big n)
  | .reject n => .error (.thrown (.big n))

def Input.native : Input → Bool
  | .plain _ => false
  | _ => true

def Input.value (i : Nat) (x : Input) : Val :=
  if x.native then .ref (i+1) else .big x.number

def arena (n : Nat) : Arena := {target := n+1, firstTag := 0}

def values : Nat → List Input → List Val
  | _, [] => []
  | i, x :: xs => x.value i :: values (i+1) xs

def queue : Nat → List Input → List Job
  | _, [] => []
  | i, x :: xs => .reaction (.resume i) x.out :: queue (i+1) xs

def mint (p : Ref) (x : Input) (s : Promises.State) : Option Promises.State := do
  let (pair,s) ← create p s
  forward {} pair x.out s

def evaluate : Nat → List Input → Promises.State → Option Promises.State
  | _, [], s => some s
  | i, x :: xs, s =>
    (if x.native then mint (i+1) x s else some s) >>= evaluate (i+1) xs

def registerAll (kind : Kind) (items : List Input) : Option Session := do
  let s ← evaluate 0 items {}
  start {} kind (arena items.length) (values 0 items) s

theorem queue_length (i : Nat) (items : List Input) : (queue i items).length = items.length := by
  induction items generalizing i <;> simp [queue, *]

theorem values_length (i : Nat) (items : List Input) : (values i items).length = items.length := by
  induction items generalizing i <;> simp [values, *]

-- Available cells are shared by both the explicit promises and the
-- wrappers introduced later. Only the explicit promises occupy [1,n].
structure Fresh (i : Nat) (s : Promises.State) : Prop where
  promises : ∀ p, i < p → s.promises p = none
  cells : ∀ j, s.next ≤ j → s.cells j = none

def Prepared : Nat → List Input → Promises.State → Prop
  | _, [], _ => True
  | i, x :: xs, s =>
    (x.native → s.promises (i+1) = some (.settled x.out)) ∧ Prepared (i+1) xs s

def created (p : Ref) (s : Promises.State) : Promises.State :=
  {(s.putStatus p (.pending [])).mark ⟨p,s.next⟩ false with next := s.next+1}

def minted (p : Ref) (x : Input) (s : Promises.State) : Promises.State :=
  let openCell := created p s
  let locked := openCell.mark ⟨p,s.next⟩ true
  (locked.putStatus p (.settled x.out)).record (.settle p x.out)

section
variable {s t : Promises.State} {p : Ref} {i n : Nat} {items : List Input} {x : Input}

theorem create_fresh (free : s.promises p = none) (cell : s.cells s.next = none) :
    create p s = some (⟨p,s.next⟩,created p s) := by
  simp [create, free, issue, created, Promises.State.putStatus, cell, _root_.guard]

theorem mint_fresh (free : s.promises p = none) (cell : s.cells s.next = none) (x : Input) :
    mint p x s = some (minted p x s) := by
  rw [mint, create_fresh free cell]
  have unused : (created p s).cells s.next = some (p,false) := by
    simp [created, Promises.State.mark]
  let pair : Resolver := ⟨p,s.next⟩
  let locked := (created p s).mark pair true
  have ready : locked.promises p = some (.pending []) := by
    simp [locked, created, Promises.State.mark, Promises.State.putStatus]
  have direct : forward {} pair x.out (created p s) = settle p x.out locked := by
    cases x <;> exact claim_open _ unused
  change forward {} pair x.out (created p s) = _
  rw [direct, settle_fifo _ ready]
  simp [pair, locked, minted, created, Promises.State.record, Promises.State.mark,
    Promises.State.putStatus]

theorem minted_earlier {q : Ref} (ne : q ≠ p) :
    (minted p x s).promises q = s.promises q := by
  simp [minted, created, Promises.State.record, Promises.State.mark,
    Promises.State.putStatus, ne]

theorem minted_current (p : Ref) (x : Input) (s : Promises.State) :
    (minted p x s).promises p = some (.settled x.out) := by
  simp [minted, Promises.State.record]

theorem minted_cells (p : Ref) (x : Input)
    (fresh : ∀ j, s.next ≤ j → s.cells j = none) :
    ∀ j, (minted p x s).next ≤ j → (minted p x s).cells j = none := by
  intro j later
  change s.next+1 ≤ j at later
  simp [minted, created, Promises.State.mark, Promises.State.record,
    Promises.State.putStatus, show j ≠ s.next by omega, fresh j (by omega)]

theorem Prepared.transfer (registered : Prepared i items s)
    (same : ∀ j, i < j → j ≤ i + items.length → t.promises j = s.promises j) :
    Prepared i items t := by
  induction items generalizing i with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.length_cons] at same
    exact ⟨fun h => (same (i+1) (by omega) (by omega)).trans (registered.1 h),
      ih registered.2 (fun j gt le => same j (by omega) (by omega))⟩

private theorem eval_one (free : Fresh i s) (x : Input) :
    ∃ t, (if x.native then mint (i+1) x s else some s) = some t ∧ Fresh (i+1) t ∧
      (∀ j, j ≤ i → t.promises j = s.promises j) ∧ t.jobs = s.jobs ∧
      (x.native → t.promises (i+1) = some (.settled x.out)) := by
  cases h : x.native with
  | false =>
    exact ⟨s,rfl,⟨fun p lt => free.promises p (by omega), free.cells⟩,
      fun _ _ => rfl, rfl, by simp⟩
  | true =>
    refine ⟨minted (i+1) x s, mint_fresh (free.promises _ (Nat.lt_succ_self i))
      (free.cells _ .refl) x, ⟨?_,minted_cells _ _ free.cells⟩, ?_, rfl, fun _ => minted_current _ _ _⟩
    · intro p later
      exact (minted_earlier (show p ≠ i+1 by omega)).trans (free.promises p (by omega))
    · intro j le
      exact minted_earlier (show j ≠ i+1 by omega)

theorem evaluated (free : Fresh i s) (items : List Input) :
    ∃ t, evaluate i items s = some t ∧ Fresh (i + items.length) t ∧
      (∀ j, j ≤ i → t.promises j = s.promises j) ∧ t.jobs = s.jobs ∧ Prepared i items t := by
  induction items generalizing i s with
  | nil => exact ⟨s,rfl,free,fun _ _ => rfl,rfl,trivial⟩
  | cons x xs ih =>
    obtain ⟨u, first, fresh, keep, idle, ready⟩ := eval_one free x
    obtain ⟨t, more, later, same, jobs, rest⟩ := ih fresh
    refine ⟨t, by rw [evaluate,first]; exact more, ?_,
      fun j le => (same j (by omega)).trans (keep j le), jobs.trans idle,
      fun native => (same _ .refl).trans (ready native), rest⟩
    rw [List.length_cons, show i + (xs.length + 1) = i + 1 + xs.length by omega]
    exact later

end

structure Pending (a : Arena) (pair : Resolver) (s : Promises.State) : Prop where
  target : pair.promise = a.target
  openCell : s.cells pair.cell = some (pair.promise,false)
  waiting : s.promises pair.promise = some (.pending [])
  array : s.promises a.array = none
  ordinary : a.arrayProto = none

structure Installing (a : Arena) (pair : Resolver) (i : Nat) (items : List Input)
    (s : Promises.State) : Prop where
  initial : a.firstTag = 0
  pending : Pending a pair s
  earlier : pair.cell < s.next
  below : i + items.length < a.target
  cells : ∀ j, s.next ≤ j → s.cells j = none
  wrappers : ∀ j, i ≤ j → s.promises (a.wrapper j) = none
  prepared : Prepared i items s

section
variable {a : Arena} {pair : Resolver} {s : Promises.State}
    {i : Nat} {items : List Input} {x : Input}

theorem Pending.jobs (p : Pending a pair s) (jobs : List Job) :
    Pending a pair {s with jobs} :=
  ⟨p.target, p.openCell, p.waiting, p.array, p.ordinary⟩

theorem Installing.jobs (ok : Installing a pair i items s) (jobs : List Job) :
    Installing a pair i items {s with jobs} :=
  ⟨ok.initial,ok.pending.jobs jobs,ok.earlier,ok.below,ok.cells,ok.wrappers,
    ok.prepared.transfer (fun _ _ _ => rfl)⟩

private theorem wrapper_later (a : Arena) (i : Nat) : a.target < a.wrapper i :=
  (show ∀ p : Nat, p < p + 3 + 2*i by omega) a.target

theorem entering (free : Fresh items.length s) (inputs : Prepared 0 items s) :
    let a := arena items.length
    Installing a ⟨a.target,s.next⟩ 0 items (created a.target s) := by
  let a := arena items.length
  refine ⟨rfl, ⟨rfl,?_,?_,?_,rfl⟩, Nat.lt_succ_self _, by simp [arena], ?_, ?_, ?_⟩
  · simp [created, Promises.State.mark]
  · simp [created, Promises.State.mark]
  · have after : items.length < a.array := Nat.lt_succ_of_lt (Nat.lt_succ_self _)
    have ne : a.array ≠ a.target := by simp [Arena.array]
    change (created a.target s).promises a.array = none
    simp [created, Promises.State.mark, Promises.State.putStatus, ne, free.promises _ after]
  · intro j lt
    change s.next + 1 ≤ j at lt
    simp [created, Promises.State.mark, Promises.State.putStatus, show j ≠ s.next by omega,
      free.cells j (by omega)]
  · intro j _
    have after : items.length < a.wrapper j := by simp [a,arena,Arena.wrapper]; omega
    have ne : a.wrapper j ≠ a.target := Nat.ne_of_gt (wrapper_later a j)
    change (created a.target s).promises (a.wrapper j) = none
    simp [created, Promises.State.mark, Promises.State.putStatus, ne, free.promises _ after]
  · apply inputs.transfer
    intro j _ le
    have ne : j ≠ (arena items.length).target := by simp [arena]; omega
    simp [created, Promises.State.mark, Promises.State.putStatus, ne]

theorem wrap (n : Int) {p : Ref} (free : s.promises p = none)
    (cell : s.cells s.next = none) :
    promiseResolve {} p (.big n) s = some (p,minted p (.plain n) s) := by
  have hit := mint_fresh free cell (.plain n)
  rw [mint, create_fresh free cell] at hit
  change resolve {} ⟨p,s.next⟩ (.big n) (created p s) = _ at hit
  simp [promiseResolve, Val.big, create_fresh free cell]
  rw [show resolve {} ⟨p,s.next⟩ (.prim (.big n)) (created p s) = _ from hit]
  rfl

theorem Installing.wrapper (n : Int) (ok : Installing a pair i (.plain n :: items) s) :
    Installing a pair (i+1) items (minted (a.wrapper i) (.plain n) s) := by
  have upper := ok.below
  simp only [List.length_cons] at upper
  have lt := wrapper_later a i
  have target : pair.promise ≠ a.wrapper i := ok.pending.target ▸ Nat.ne_of_lt lt
  have output : a.array ≠ a.wrapper i := (show ∀ p : Nat, p+1 ≠ p+3+2*i by omega) a.target
  refine ⟨ok.initial, ⟨ok.pending.target, ?_, (minted_earlier target).trans ok.pending.waiting,
    (minted_earlier output).trans ok.pending.array, ok.pending.ordinary⟩,
    Nat.lt_succ_of_lt ok.earlier, by omega, minted_cells _ _ ok.cells, ?_, ?_⟩
  · simp [minted, created, Promises.State.record, Promises.State.putStatus, Promises.State.mark,
      Nat.ne_of_lt ok.earlier, ok.pending.openCell]
  · intro j later
    have ne : a.wrapper j ≠ a.wrapper i := (show ∀ p : Nat, p+3+2*j ≠ p+3+2*i by omega) a.target
    exact (minted_earlier ne).trans (ok.wrappers j (by omega))
  · apply Prepared.transfer (s := s) ok.prepared.2
    intro j lo hi
    exact minted_earlier (Nat.ne_of_lt (Nat.lt_trans (show j < a.target by omega) lt))

theorem Installing.input (ok : Installing a pair i (x :: items) s) :
    ∃ p t, promiseResolve {} (a.wrapper i) (x.value i) s = some (p,t) ∧
      t.promises p = some (.settled x.out) ∧ t.jobs = s.jobs ∧ Installing a pair (i+1) items t := by
  cases native : x.native with
  | true =>
    have hit := ok.prepared.1 native
    refine ⟨i+1,s,?_,hit,rfl,ok.initial,ok.pending,ok.earlier,?_,ok.cells,
      fun j le => ok.wrappers j (by omega),ok.prepared.2⟩
    · rw [Input.value, ite_eq_left native]
      exact native_reuse {} _ _ _ (by simp [hit])
    · have upper := ok.below
      simp only [List.length_cons] at upper
      omega
  | false =>
    cases x with
    | plain n =>
      exact ⟨_,_,wrap n (ok.wrappers i .refl) (ok.cells s.next .refl),
        minted_current _ _ _,rfl,ok.wrapper n⟩
    | resolve | reject => contradiction

theorem installed (ok : Installing a pair i items s) :
    ∃ t, install {} a i (values i items) s = some t ∧ Pending a pair t ∧
      t.jobs = s.jobs ++ queue i items := by
  induction items generalizing i s with
  | nil => exact ⟨s,rfl,ok.pending,(List.append_nil _).symm⟩
  | cons x xs ih =>
    obtain ⟨p,t,first,status,same,later⟩ := ok.input
    let jobs := t.jobs ++ [Job.reaction (.resume (a.firstTag+i)) x.out]
    obtain ⟨u,rest,done,order⟩ := ih (later.jobs jobs)
    refine ⟨u,?_,done,?_⟩
    · simp only [values, install, first, Option.bind_eq_bind, Option.bind_some,
        subscribe_settled _ status]
      exact rest
    · simpa [jobs, ok.initial, same, queue] using order

theorem registered (kind : Kind) (x : Input) (xs : List Input)
    (size : xs.length + 1 ≤ 4294967295) :
    ∃ r, registerAll kind (x :: xs) = some r ∧
      r.frame.kind = kind ∧ r.frame.arena = arena (xs.length+1) ∧
      r.frame.slots = List.replicate (xs.length + 1) none ∧
      Pending r.frame.arena r.frame.pair r.state ∧ r.state.jobs = queue 0 (x :: xs) := by
  have free : Fresh 0 {} := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨s, built, room, _, empty, inputs⟩ := evaluated free (x :: xs)
  rw [Nat.zero_add] at room
  let a := arena (xs.length+1)
  have allocated := create_fresh (p := a.target) (room.promises _ (Nat.lt_succ_self _))
    (room.cells s.next .refl)
  obtain ⟨t, prepared, pending, jobs⟩ := installed (entering room inputs)
  have length : (values 1 xs).length = xs.length := values_length _ _
  have entered := nonempty_registration (v := x.value 0) (vs := values 1 xs) (kind := kind)
    (by simp [length, size]) allocated prepared
  rw [length] at entered
  have order : t.jobs = queue 0 (x :: xs) := by
    change t.jobs = s.jobs ++ queue 0 (x :: xs) at jobs
    simpa [empty] using jobs
  exact ⟨_, by rw [registerAll, built]; exact entered, rfl,rfl,rfl,pending,order⟩
end

end ECMA.Promises.Combinators.Source
