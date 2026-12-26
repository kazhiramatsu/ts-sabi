import PromiseCombinatorsResults

/- No other jobs or thenables can enter this closed queue. Every
   registered input supplies one reaction in source order. A single
   winner locks the shared resolving functions, but the remaining
   callbacks still run. The last non-winning callback publishes the
   ordered aggregate, unless this is an empty race. -/
namespace ECMA.Promises.Combinators.Source
open Objects

def advance : Nat → Session → Option Session
  | 0, r => some r
  | n+1, r => do
    let (s,none) ← turn {} r | none
    advance n s

def execute (kind : Kind) (items : List Input) : Option Session :=
  registerAll kind items >>= advance items.length

def aggregate : Kind → List Input → Option Answer
  | .all, xs => some (.values xs)
  | .allSettled, xs => some (.snapshots xs)
  | .any, xs => some (.aggregate xs)
  | .race, _ => none

def wins (kind : Kind) (x : Input) := immediate kind x.out

def expected (kind : Kind) (xs : List Input) : Option Answer :=
  match xs.find? (wins kind) with
  | some x => some (.single x)
  | none => aggregate kind xs

def Quiet (kind : Kind) (xs : List Input) := ∀ x ∈ xs, wins kind x = false

def filled (xs : List Input) := xs.map fun x => some x.out
def slots (past : List Input) (n : Nat) := filled past ++ List.replicate n none

section
variable {kind : Kind} {past : List Input} {x : Input}

theorem Quiet.find (q : Quiet kind past) : past.find? (wins kind) = none :=
  List.find?_eq_none.mpr (fun x mem => by simp [q x mem])

theorem Quiet.add (q : Quiet kind past) (no : wins kind x = false) :
    Quiet kind (past ++ [x]) := by
  intro y mem
  rcases List.mem_append.mp mem with prev | last
  · exact q y prev
  · rw [List.mem_singleton.mp last, no]

theorem Quiet.first (q : Quiet kind past) (now : wins kind x = true) (rest : List Input) :
    expected kind (past ++ x :: rest) = some (.single x) := by
  simp [expected, List.find?_append, q.find, now]

theorem Quiet.collected (q : Quiet kind past) :
    collect (filled past) kind = (aggregate kind past).map Answer.delivery := by
  cases kind with
  | race => rfl
  | allSettled =>
    apply (all_snapshots _).mpr
    simp [filled,Function.comp_def]
  | all =>
    apply (all_values _).mpr
    simp only [filled,List.map_map]
    apply List.map_congr_left
    intro z mem
    have no := q z mem
    cases z with
    | plain | resolve => rfl
    | reject => contradiction
  | any =>
    apply (any_errors _).mpr
    simp only [filled,List.map_map]
    apply List.map_congr_left
    intro z mem
    have no := q z mem
    cases z with
    | reject => rfl
    | plain | resolve => contradiction

theorem Quiet.last (q : Quiet kind past) (no : wins kind x = false) :
    ∃ answer, expected kind (past ++ [x]) = some answer ∧
      collect (filled (past ++ [x])) kind = some answer.delivery := by
  have quiet := q.add no
  rw [expected, quiet.find, quiet.collected]
  cases kind with
  | race => contradiction
  | all | allSettled | any => exact ⟨_,rfl,rfl⟩

theorem blank (past : List Input) (n : Nat) :
    (slots past (n+1))[past.length]? = some none := by
  rw [slots, List.getElem?_append_right (by simp [filled])]
  simp [filled]

theorem store (past : List Input) (n : Nat) (x : Input) :
    (slots past (n+1)).set past.length (some x.out) = slots (past ++ [x]) n := by
  rw [slots, List.set_append_right _ _ (by simp [filled])]
  simp [slots, filled, List.replicate_succ]

end

section
variable {s t : Promises.State} {f g : Frame} {r : Session} {i : Nat} {xs : List Input}
    {x : Input} {result : Option Delivery} {answer : Answer}

theorem react_shape (f : Frame) (i : Nat) (out : Outcome) :
    let g := (f.react i out).1
    g.arena = f.arena ∧ g.pair = f.pair ∧ g.slots.length = f.slots.length := by
  simp only [Frame.react]
  split
  · exact ⟨rfl,rfl,rfl⟩
  · split <;> simp

theorem turn_head (base : f.arena.firstTag = 0) (valid : i < f.slots.length)
    (jobs : s.jobs = queue i (x :: xs))
    (react : f.react i x.out = (g,result))
    (done : publish {} g {s with jobs := queue (i+1) xs} result = some t) :
    turn {} ⟨f,s⟩ = some (⟨g,t⟩,none) := by
  simp [turn, step, jobs, queue, dispatch, route, base, valid, notify, react, done, _root_.guard]

theorem drain_locked (base : f.arena.firstTag = 0)
    (published : Published f.arena f.pair answer s)
    (size : f.slots.length = i + xs.length) (jobs : s.jobs = queue i xs) :
    ∃ r, advance xs.length ⟨f,s⟩ = some r ∧
      Published f.arena f.pair answer r.state ∧ r.state.jobs = [] := by
  induction xs generalizing f s i with
  | nil => exact ⟨_,rfl,published,jobs⟩
  | cons x xs ih =>
    let g := (f.react i x.out).1
    let result := (f.react i x.out).2
    let t := {s with jobs := queue (i+1) xs}
    obtain ⟨a, p, count⟩ := react_shape f i x.out
    change g.arena = f.arena at a
    change g.pair = f.pair at p
    change g.slots.length = f.slots.length at count
    simp only [List.length_cons] at size
    have ready : Published g.arena g.pair answer t := by
      rw [a,p]
      exact published.jobs _
    have ran := turn_head base (show i < f.slots.length by omega) jobs
      (show f.react i x.out = (g,result) from rfl)
      (publish_locked (f := g) (s := t) {} result ready.locked)
    obtain ⟨r, rest, kept, idle⟩ := ih (a ▸ base) ready (i := i+1) (by omega) rfl
    rw [a,p] at kept
    exact ⟨r, by simp [advance,ran,rest], kept, idle⟩

theorem store_reaction {past : List Input} (no : wins f.kind x = false)
    (count : f.slots = slots past (xs.length+1)) :
    f.react past.length x.out =
      ({f with slots := slots (past ++ [x]) xs.length},
        collect (slots (past ++ [x]) xs.length) f.kind) := by
  unfold wins at no
  simp [Frame.react, no, count, blank, store]

theorem drain_pending {f : Frame} {s : Promises.State}
    (x : Input) (xs past : List Input) (base : f.arena.firstTag = 0)
    (ready : Pending f.arena f.pair s) (quiet : Quiet f.kind past)
    (count : f.slots = slots past (xs.length+1))
    (jobs : s.jobs = queue past.length (x :: xs)) :
    ∃ answer r, expected f.kind (past ++ x :: xs) = some answer ∧
      advance (xs.length+1) ⟨f,s⟩ = some r ∧
      Published f.arena f.pair answer r.state ∧ r.state.jobs = [] := by
  have size : f.slots.length = past.length + (xs.length+1) := by simp [count, slots, filled]
  have valid : past.length < f.slots.length := by omega
  let t := {s with jobs := queue (past.length + 1) xs}
  have pending : Pending f.arena f.pair t := ready.jobs _
  cases win : wins f.kind x with
  | true =>
    have react := react_immediate (f := f) (out := x.out) past.length win
    have ran := turn_head base valid jobs react (pending.delivers (f := f) (.single x))
    have locked := pending.published (.single x)
    obtain ⟨r, rest, kept, idle⟩ := drain_locked (f := f) (i := past.length+1) (xs := xs)
      base locked (by omega) (published_jobs _ _ _ _)
    exact ⟨_,r,quiet.first win xs, by simp [advance,ran,rest], kept,idle⟩
  | false =>
    have react := store_reaction (f := f) (xs := xs) win count
    cases xs with
    | nil =>
      obtain ⟨answer, result, collected⟩ := quiet.last win
      have eq : slots (past ++ [x]) ([] : List Input).length = filled (past ++ [x]) := by simp [slots]
      rw [eq, collected] at react
      let g := {f with slots := filled (past ++ [x])}
      have ran := turn_head base valid jobs react (pending.delivers (f := g) answer)
      exact ⟨answer,_,result, by rw [List.length_nil, advance, ran]; rfl,
        pending.published answer, published_jobs _ _ _ _⟩
    | cons y rest =>
      let g := {f with slots := slots (past ++ [x]) (rest.length+1)}
      have missing := wait_for_every_slot f.kind (blank (past ++ [x]) rest.length)
      rw [List.length_cons,missing] at react
      have ran := turn_head base valid jobs react
        (show publish {} g t none = some t from rfl)
      obtain ⟨answer,r,result,more,kept,idle⟩ := drain_pending (f := g) (s := t)
        y rest (past ++ [x]) base pending (quiet.add win) rfl (by simp [t])
      have result' : expected f.kind (past ++ x :: y :: rest) = some answer := by
        simpa [g] using result
      exact ⟨answer,r,result', by rw [advance,ran]; exact more,kept,idle⟩
termination_by xs.length

theorem advance_trace {n : Nat} {r t : Session} (ran : advance n r = some t) :
    ∃ seen, seen.length = n ∧ QueueTrace {} r.state seen t.state := by
  induction n generalizing r with
  | zero => cases ran; exact ⟨[],rfl,.stop _⟩
  | succ n ih =>
    rw [advance] at ran
    obtain ⟨⟨u,msg⟩,stepped,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases msg with
    | some => cases ran
    | none =>
      obtain ⟨j,head⟩ := turn_trace stepped
      obtain ⟨seen,len,tail⟩ := ih ran
      exact ⟨j :: seen,by simp [len],head.append tail⟩

theorem dispatched {r t : Session} {items : List Input}
    (registered : r.state.jobs = queue 0 items)
    (ran : advance items.length r = some t) :
    QueueTrace {} r.state (queue 0 items) t.state := by
  obtain ⟨seen,len,trace⟩ := advance_trace ran
  have eq : r.state.jobs.length = seen.length := by rw [registered, queue_length, len]
  have order := trace.dispatched (Nat.le_of_eq eq)
  rw [eq, List.take_length, registered] at order
  exact order ▸ trace

-- No other resolver can be invoked in this closed program. There is
-- no future transition out of an empty race on this host.
def PendingForever (a : Arena) (r : Session) : Prop :=
  r.state.promises a.target = some (.pending []) ∧
  turn {} r = none ∧ ∀ n, advance (n+1) r = none

theorem empty_race_pending {r : Session} (registered : registerAll .race [] = some r) :
    PendingForever (arena 0) r := by
  have idle : turn {} r = none := by cases registered; rfl'
  refine ⟨by cases registered; rfl',idle,?_⟩
  intro n
  rw [advance,idle]
  rfl

theorem no_winner (kind : Kind) (items : List Input) :
    expected kind items = none ↔ kind = .race ∧ items = [] := by
  cases kind with
  | race => cases items <;> simp [expected, aggregate, List.find?_cons, wins, immediate]
  | all | allSettled | any => unfold expected; split <;> simp [aggregate]

def OutcomeSpec (a : Arena) (r : Session) : Option Answer → Prop
  | some answer => ∃ pair, Published a pair answer r.state
  | none => PendingForever a r

theorem empty (kind : Kind) :
    ∃ r, registerAll kind [] = some r ∧ r.state.jobs = [] ∧
      OutcomeSpec (arena 0) r (expected kind []) := by
  have made : (registerAll kind []).isSome := by cases kind <;> rfl'
  obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp made
  refine ⟨r,hit,?_,?_⟩
  · cases kind <;> cases hit <;> rfl'
  cases kind with
  | race => exact empty_race_pending hit
  | all | allSettled | any =>
    cases hit
    exact ⟨⟨1,0⟩,rfl,by rfl',by rfl',⟨fun _ => {},by rfl'⟩⟩

theorem runs (kind : Kind) (items : List Input) (size : items.length ≤ 4294967295) :
    ∃ r t, registerAll kind items = some r ∧ r.state.jobs = queue 0 items ∧
      advance items.length r = some t ∧ t.state.jobs = [] ∧
      OutcomeSpec (arena items.length) t (expected kind items) := by
  cases items with
  | nil =>
    obtain ⟨r, hit, idle, correct⟩ := empty kind
    exact ⟨r,r,hit,idle,rfl,idle,correct⟩
  | cons x xs =>
    obtain ⟨r, entered, k, a, blanks, pending, jobs⟩ := registered kind x xs size
    have base : r.frame.arena.firstTag = 0 := by rw [a]; rfl
    obtain ⟨answer,t,result,ran,published,idle⟩ := drain_pending (f := r.frame) (s := r.state)
      x xs [] base pending (by intro y mem; contradiction) blanks jobs
    refine ⟨r,t,entered,jobs,ran,idle,?_⟩
    rw [List.nil_append, k] at result
    rw [result, List.length_cons, ← a]
    exact ⟨_,published⟩

structure Specification (kind : Kind) (items : List Input) (t : Session) : Prop where
  trace : ∃ r, registerAll kind items = some r ∧ r.state.jobs = queue 0 items ∧
    QueueTrace {} r.state (queue 0 items) t.state
  idle : t.state.jobs = []
  outcome : OutcomeSpec (arena items.length) t (expected kind items)

theorem total (kind : Kind) (items : List Input) (size : items.length ≤ 4294967295) :
    ∃ t, execute kind items = some t ∧ Specification kind items t := by
  obtain ⟨r,t,entered,jobs,ran,idle,out⟩ := runs kind items size
  refine ⟨t,?_,⟨r,entered,jobs,dispatched jobs ran⟩,idle,out⟩
  rw [execute,entered]
  exact ran

end

end ECMA.Promises.Combinators.Source
