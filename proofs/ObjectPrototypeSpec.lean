import ObjectPrototypeScenario

/- A public static predicate checks 'in' and 'instanceof' in either
   order, observing ECMAScript short-circuit evaluation. The exported
   operation sets the prototype twice, calls this predicate once and
   returns a Boolean expression of the three local results. -/
namespace ECMA.Objects.Prototypes.Spec
open Source

inductive Join where
  | single | both | either
  deriving DecidableEq

structure Probe where
  brandFirst : Bool
  join : Join
  deriving DecidableEq

def Probe.more (q : Probe) (first : Bool) : Bool :=
  match q.join with
  | .single => false
  | .both => first
  | .either => !first

def Probe.select (q : Probe) (has brand : α) := if q.brandFirst then brand else has

def Probe.eval (q : Probe) (has brand : Bool) :=
  let first := q.select has brand
  if q.more first then q.select brand has else first

def Probe.run (q : Probe) (has brand : Action Bool) : Action Bool := do
  let first ← q.select has brand
  if q.more first then q.select brand has else ret first

variable {s : Heap} {m : Site} {x : Ref} {p : Option Ref} {fuel : Nat} {d : Profile}

theorem Probe.checked (q : Probe) {has brand : Action Bool} {a b : Bool}
    (left : has s = some ⟨s, .ok a, []⟩) (right : brand s = some ⟨s, .ok b, []⟩) :
    q.run has brand s = some ⟨s, .ok (q.eval a b), []⟩ := by
  have first : q.select has brand s = some ⟨s, .ok (q.select a b), []⟩ := by
    unfold select; split <;> assumption
  have next : q.select brand has s = some ⟨s, .ok (q.select b a), []⟩ := by
    unfold select; split <;> assumption
  unfold run eval
  apply bind_ok (ys := []) first
  dsimp only
  split
  · exact next
  · rfl

def Site.event (m : Site) (x : Ref) : Event :=
  .call m.methodRef (.ref m.cls.ctor) [.ref x]

def Probe.call (q : Probe) (h : Hooks) (m : Site) (fuel : Nat) (x : Ref) : Action Bool := do
  let .ref fn ← ordinaryGet h 1 m.cls.ctor acceptsKey (.ref m.cls.ctor) | typeError
  if fn ≠ m.methodRef then unsupported else do
    emit (m.event x)
    q.run (inOperator key (fuel + 1) (.ref x)) (defaultInstanceOf h 1 fuel m.cls.ctor (.ref x))

theorem Probe.called (q : Probe) (h : Hooks) {has brand : Bool}
    (linked : Linked s m)
    (left : hasAlong s key (fuel + 1) (some x) = some has)
    (right : inherits s m.cls.prototype fuel (s x).proto = some brand) :
    q.call h m fuel x s = some ⟨s, .ok (q.eval has brand), [m.event x]⟩ := by
  have get : ordinaryGet h 1 m.cls.ctor acceptsKey (.ref m.cls.ctor) s =
      some ⟨s, .ok (.ref m.methodRef), []⟩ := (Resolves.own linked.2).get 0
  unfold call
  apply bind_ok (ys := [m.event x]) get
  simp only [ne_eq, not_true, ite_false]
  exact bind_ok (xs := [m.event x]) (ys := []) rfl
    (q.checked (inOperator_hit left).1 (defaultInstanceOf_own h linked.1 right).1)

-- The static method has a total, getter-free behavior of its own even
-- when invoked independently of the exported prototype update.
theorem Probe.total (q : Probe) (h : Hooks) (linked : Linked s m)
    (path : Fits s (s x).proto fuel) :
    ∃ has brand : Bool, (has = true ↔ HasAlong s key (some x)) ∧
      (brand = true ↔ Reach s m.cls.prototype (s x).proto) ∧
      q.call h m fuel x s = some ⟨s, .ok (q.eval has brand), [m.event x]⟩ := by
  obtain ⟨_, chain, bound⟩ := path
  obtain ⟨has, left⟩ := (Depth.next chain).has (Nat.succ_le_succ bound) key
  obtain ⟨brand, right⟩ := chain.inherits bound m.cls.prototype
  exact ⟨has, brand, hasAlong_iff left, inherits_iff right, q.called h linked left right⟩

inductive Local where
  | accepted | repeated | matched
  deriving DecidableEq

inductive Measure where
  | same | extensible | cycle | own | inherited | branded
  | binding (name : Local)
  | result
  deriving DecidableEq

inductive Formula (α : Type) where
  | lit (value : Bool)
  | var (name : α)
  | neg (e : Formula α)
  | eq (sign : Bool) (left right : Formula α)
  | both (left right : Formula α)
  | either (left right : Formula α)
  | branch (test yes no : Formula α)
  deriving DecidableEq

def Formula.eval (value : α → Bool) : Formula α → Bool
  | .lit b => b
  | .var id => value id
  | .neg e => !e.eval value
  | .eq sign l r => ((l.eval value == r.eval value) == sign)
  | .both l r => l.eval value && r.eval value
  | .either l r => l.eval value || r.eval value
  | .branch g l r => if g.eval value then l.eval value else r.eval value

structure File where
  marker : Ident
  name : Ident
  item : Ident
  parent : Ident
  parameter : Ident
  probe : Probe
  result : Formula Local
  post : Formula Measure
  deriving DecidableEq

structure Reply where
  accepted : Bool
  repeated : Bool
  matched : Bool
  result : Bool
  deriving DecidableEq, Repr

structure Observation where
  profile : Profile
  reply : Reply
  deriving DecidableEq, Repr

def binding (accepted repeated matched : Bool) : Local → Bool
  | .accepted => accepted
  | .repeated => repeated
  | .matched => matched

def Observation.value (o : Observation) : Measure → Bool
  | .same => o.profile.position == .same
  | .extensible => o.profile.extensible
  | .cycle => o.profile.position == .cycle
  | .own => o.profile.own
  | .inherited => o.profile.inherited
  | .branded => o.profile.branded
  | .binding i => binding o.reply.accepted o.reply.repeated o.reply.matched i
  | .result => o.reply.result

def File.reply (f : File) (accepted repeated matched : Bool) : Reply :=
  ⟨accepted, repeated, matched, f.result.eval (binding accepted repeated matched)⟩

def File.observe (f : File) (d : Profile) : Observation :=
  ⟨d, f.reply d.success d.success (f.probe.eval (d.own || d.inherited) d.branded)⟩

def File.holds (f : File) (o : Observation) := f.post.eval o.value

def File.invoke (f : File) (h : Hooks) (m : Site) (fuel : Nat) (x : Ref) (p : Option Ref) :
    Action Reply := do
  let accepted ← ordinarySetPrototypeOf fuel x p
  let repeated ← ordinarySetPrototypeOf fuel x p
  let matched ← f.probe.call h m fuel x
  ret (f.reply accepted repeated matched)

def File.outcome (f : File) (s : Heap) (m : Site) (x : Ref) (p : Option Ref) (d : Profile) :
    Finish Reply :=
  ⟨d.target s x p, .ok (f.observe d).reply, d.log x p ++ [m.event x]⟩

theorem File.executed (f : File) (h : Hooks) (ok : Admitted s m x p fuel)
    (facts : Describes s m x p fuel d) :
    f.invoke h m fuel x p s = some (f.outcome s m x p d) := by
  obtain ⟨_, chain, bound⟩ := ok.candidate
  obtain ⟨left, right⟩ := facts.probes
  have call := f.probe.called h (ok.linked_target d) left right
  unfold invoke outcome
  apply bind_ok (ys := [m.event x]) (facts.change.run chain bound)
  apply bind_ok (ys := [m.event x]) (facts.repeated ok)
  exact bind_ok (ys := []) call rfl

def profiles : List Profile :=
  [Position.same, .separate, .cycle].flatMap fun position =>
  [false, true].flatMap fun extensible =>
  [false, true].flatMap fun own =>
  [false, true].flatMap fun inherited =>
  [false, true].map fun branded => ⟨position, extensible, own, inherited, branded⟩

theorem covers (d : Profile) : d ∈ profiles := by
  have boolean (v : Bool) : v ∈ [false, true] := by cases v <;> simp
  have tag : d.position ∈ [Position.same, .separate, .cycle] := by cases d.position <;> simp
  simp only [profiles, List.mem_flatMap, List.mem_map]
  exact ⟨_, tag, _, boolean d.extensible, _, boolean d.own, _, boolean d.inherited,
    _, boolean d.branded, rfl⟩

def File.bad (f : File) (d : Profile) := !(f.holds (f.observe d))
def File.verify (f : File) := (profiles.find? f.bad).isNone
def File.counterexample (f : File) := (profiles.find? f.bad).map f.observe

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ d, f.holds (f.observe d) = true := by
  simp only [verify, Option.isNone_iff_eq_none, List.find?_eq_none, bad, Bool.not_eq_true',
    Bool.not_eq_false]
  exact ⟨fun good d => good d (covers d), fun good d _ => good d⟩

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.observe o.profile ∧ f.holds o = false := by
  obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨rfl, by simpa [bad] using List.find?_some found⟩

end ECMA.Objects.Prototypes.Spec
