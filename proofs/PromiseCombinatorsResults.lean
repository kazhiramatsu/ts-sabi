import PromiseCombinatorsInputs

/- Exact outcome and object layouts for dense bigint inputs. The
   Promise resolution procedure still performs Get(array, "then").
   Every possible data property is noncallable in the chosen realm. -/
namespace ECMA.Promises.Combinators.Source
open Objects

inductive Answer where
  | single (x : Input)
  | values (xs : List Input)
  | snapshots (xs : List Input)
  | aggregate (xs : List Input)
  deriving DecidableEq

def Input.big (x : Input) : Val := .big x.number
def Input.reason (x : Input) : Abrupt := .thrown x.big

def Input.snapshot (a : Arena) (x : Input) : Obj :=
  let fields := match x with
    | .reject _ => [(statusKey, data rejectedText), (reasonKey, data x.big)]
    | _ => [(statusKey, data fulfilledText), (valueKey, data x.big)]
  {proto := a.objectProto, props := fields}

def Answer.delivery : Answer → Delivery
  | .single x => .single x.out
  | .values xs => .values (xs.map Input.big)
  | .snapshots xs => .snapshots (xs.map Input.out)
  | .aggregate xs => .aggregate (xs.map Input.reason)

def Answer.outcome (a : Arena) : Answer → Outcome
  | .single x => x.out
  | .values _ | .snapshots _ => .ok (.ref a.array)
  | .aggregate _ => .error (.thrown (.ref a.aggregate))

def refs (a : Arena) (n : Nat) := (List.range n).map fun i => Val.ref (a.snapshot i)

def snapshotHeap (a : Arena) (h : Heap) (xs : List Input) : Heap :=
  (xs.map (Input.snapshot a)).zipIdx.foldl (fun state (obj,i) => put state (a.snapshot i) obj) h

def Answer.heap (a : Arena) (h : Heap) : Answer → Heap
  | .single _ => h
  | .values xs => put h a.array (arrayObject a (xs.map Input.big))
  | .snapshots xs => put (snapshotHeap a h xs) a.array (arrayObject a (refs a xs.length))
  | .aggregate xs =>
    put (put h a.array (arrayObject a (xs.map Input.big))) a.aggregate (aggregateObject a)

-- A completed result retains both the lock and the visible descriptors.
structure Published (a : Arena) (pair : Resolver) (answer : Answer) (s : Promises.State) : Prop where
  target : pair.promise = a.target
  locked : s.cells pair.cell = some (pair.promise,true)
  settled : s.promises a.target = some (.settled (answer.outcome a))
  layout : ∃ h, s.heap = answer.heap a h

private theorem render_snapshots (a : Arena) (xs : List Input) (i : Nat) :
    ((xs.map Input.out).zipIdx i).mapM (fun (out,j) => snapshotObject a j out) =
      some (xs.map (Input.snapshot a)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.zipIdx_cons, List.mapM_cons, ih]
    cases x <;> rfl

private theorem reasons (a : Arena) (xs : List Input) (i : Nat) :
    ((xs.map Input.reason).zipIdx i).mapM (fun (out,j) => reasonValue a j out) =
      some (xs.map Input.big) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.zipIdx_cons, List.mapM_cons, ih]
    rfl

theorem Answer.rendered (a : Arena) (h : Heap) (answer : Answer) :
    render a h answer.delivery = some (answer.outcome a, answer.heap a h) := by
  cases answer with
  | single | values => rfl
  | aggregate xs =>
    simp only [delivery, render, reasons, Option.bind_eq_bind, Option.bind_some]
    rfl
  | snapshots xs =>
    simp only [delivery, render, render_snapshots, Option.bind_eq_bind, Option.bind_some, List.length_map]
    rfl

def Passive (values : List Val) : Prop :=
  ∀ v ∈ values, ({} : Host).function? v = none

theorem passive_values (xs : List Input) : Passive (xs.map Input.big) := by
  intro v member
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
  rfl

theorem passive_refs (a : Arena) (n : Nat) : Passive (refs a n) := by
  intro v member
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  have ne : a.snapshot i ≠ 0 := (show ∀ p : Nat, p+4+2*i ≠ 0 by omega) a.target
  simp [Host.function?, ne]

private theorem descriptor {a : Arena} {vals : List Val} {k : Key} {desc : Descriptor}
    (safe : Passive vals) (found : (arrayObject a vals).own k = some desc) :
    ∃ v, desc.kind = .data v true ∧ ({} : Host).function? v = none := by
  obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp found
  have member : (k,desc) ∈ (arrayObject a vals).props := by rw [eq]; simp
  rcases List.mem_append.mp member with element | length
  · obtain ⟨⟨v,i⟩,hit,same⟩ := List.mem_map.mp element
    have eqDesc : data v = desc := congrArg Prod.snd same
    subst desc
    have entry : vals[i]? = some v := List.mem_zipIdx_iff_getElem?.mp hit
    exact ⟨v,rfl,safe v (List.mem_of_getElem? entry)⟩
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp length)
    exact ⟨_,rfl,rfl⟩

private theorem getThen {a : Arena} {vals : List Val} {h : Heap}
    (plain : a.arrayProto = none) (current : h a.array = arrayObject a vals)
    (safe : Passive vals) :
    ∃ v, ordinaryGet ({} : Host).hooks ({} : Host).fuel a.array thenKey (.ref a.array) h =
      some ⟨h,.ok v,[]⟩ ∧ ({} : Host).function? v = none := by
  change ∃ v, ordinaryGet _ (63+1) _ _ _ _ = _ ∧ _
  cases got : (arrayObject a vals).own thenKey with
  | none =>
    refine ⟨.undef,?_,rfl⟩
    have proto : (arrayObject a vals).proto = none := plain
    rw [ordinaryGet]
    simp [Bind.bind, bindAction, Objects.current, current, got, proto, ret]
  | some desc =>
    obtain ⟨v,property,noncallable⟩ := descriptor safe got
    refine ⟨v,?_,noncallable⟩
    rw [ordinaryGet]
    simp [Bind.bind, bindAction, Objects.current, current, got, property, ret]

def finished (s : Promises.State) (p : Ref) (out : Outcome) : Promises.State :=
  (s.putStatus p (.settled out)).record (.settle p out)

section
variable {a : Arena} {pair : Resolver} {s : Promises.State}

theorem Pending.heap (p : Pending a pair s) (h : Heap) :
    Pending a pair {s with heap := h} :=
  ⟨p.target,p.openCell,p.waiting,p.array,p.ordinary⟩

private theorem complete (out : Outcome) (waiting : s.promises pair.promise = some (.pending [])) :
    settle pair.promise out s = some (finished s pair.promise out) := by
  rw [settle_fifo out waiting]
  simp [finished, Promises.State.record, Promises.State.putStatus]

theorem Pending.single (p : Pending a pair s) (x : Input) :
    forward {} pair x.out s = some (finished (s.mark pair true) pair.promise x.out) := by
  have direct : forward {} pair x.out s = settle pair.promise x.out (s.mark pair true) := by
    cases x <;> exact claim_open _ p.openCell
  rw [direct]
  exact complete (pair := pair) _ p.waiting

theorem Pending.aggregate (p : Pending a pair s) :
    forward {} pair (.error (.thrown (.ref a.aggregate))) s =
      some (finished (s.mark pair true) pair.promise (.error (.thrown (.ref a.aggregate)))) := by
  rw [forward, reject, claim_open _ p.openCell]
  exact complete (pair := pair) _ p.waiting

theorem Pending.values (p : Pending a pair s) {vals : List Val}
    (current : s.heap a.array = arrayObject a vals) (safe : Passive vals) :
    forward {} pair (.ok (.ref a.array)) s =
      some (finished ((s.mark pair true).record (.getThen a.array)) pair.promise (.ok (.ref a.array))) := by
  let t := (s.mark pair true).record (.getThen a.array)
  have ne : a.array ≠ pair.promise := by rw [p.target]; simp [Arena.array]
  have free : t.promises a.array = none := p.array
  obtain ⟨v,got,plain⟩ := getThen (h := t.heap) p.ordinary current safe
  rw [forward, resolve, claim_open _ p.openCell]
  change resolveValue {} pair.promise (.ref a.array) (s.mark pair true) = _
  simp only [resolveValue, ne, ↓reduceIte]
  change (do
    if (t.promises a.array).isSome then return ← useThen {} pair.promise a.array (.ok (.ref 0)) t
    let result ← ordinaryGet ({} : Host).hooks ({} : Host).fuel a.array thenKey (.ref a.array) t.heap
    useThen {} pair.promise a.array result.result (t.objects result)) = _
  rw [free]
  have same : t.objects (α := Val) ⟨t.heap,.ok v,[]⟩ = t := by simp [Promises.State.objects]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, got, Option.bind_eq_bind,
    Option.bind_some, same, useThen, plain]
  exact complete (pair := pair) _ p.waiting

def called (a : Arena) (pair : Resolver) (answer : Answer) (s : Promises.State) :
    Promises.State :=
  let locked := ({s with heap := answer.heap a s.heap}).mark pair true
  match answer with
  | .values _ | .snapshots _ => locked.record (.getThen a.array)
  | _ => locked

def published (a : Arena) (pair : Resolver) (answer : Answer) (s : Promises.State) :=
  finished (called a pair answer s) pair.promise (answer.outcome a)

theorem Pending.delivers {f : Frame} (p : Pending f.arena f.pair s) (answer : Answer) :
    publish {} f s (some answer.delivery) = some (published f.arena f.pair answer s) := by
  have direct : publish {} f s (some answer.delivery) =
      forward {} f.pair (answer.outcome f.arena) {s with heap := answer.heap f.arena s.heap} := by
    simp [publish, p.openCell, answer.rendered]
  rw [direct]
  have ready := p.heap (answer.heap f.arena s.heap)
  cases answer with
  | single x => exact ready.single x
  | aggregate xs => exact ready.aggregate
  | values xs => exact ready.values (put_here _ _ _) (passive_values xs)
  | snapshots xs => exact ready.values (put_here _ _ _) (passive_refs _ _)

theorem Pending.published (p : Pending a pair s) (answer : Answer) :
    Published a pair answer (published a pair answer s) := by
  refine ⟨p.target, ?_, ?_, ⟨s.heap, ?_⟩⟩
  · cases answer <;> simp [Source.published, finished, called, Promises.State.record,
      Promises.State.mark, Promises.State.putStatus]
  · simp [Source.published, finished, Promises.State.record, Promises.State.putStatus, p.target]
  · cases answer <;> rfl

theorem published_jobs (a : Arena) (pair : Resolver) (answer : Answer) (s : Promises.State) :
    (published a pair answer s).jobs = s.jobs := by
  cases answer <;> rfl

theorem Published.jobs {answer : Answer} (p : Published a pair answer s) (jobs : List Job) :
    Published a pair answer {s with jobs} :=
  ⟨p.target,p.locked,p.settled,p.layout⟩

end
end ECMA.Promises.Combinators.Source
