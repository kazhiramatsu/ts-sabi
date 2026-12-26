import ObjectLocalSyntax

/- A non-strict JS Script. The only dynamically resolved identifier is
   "value". The binding object and its optional prototype are fresh,
   extensible, and have only writable data descriptors. The lexical
   record already contains value. The optional mask is a null-prototype
   object at the well-known Symbol.unscopables key. No user hook runs
   between resolving the reference and evaluating the right hand side. -/
namespace ECMA.Objects.WithEnv
open Classes (key)
open Locals (noHooks)

abbrev Formula := Locals.Expr

structure State where
  lexical : Int
  own : Option Int
  parent : Option Int
  mask : Option Bool
  deriving DecidableEq, Repr

def State.field (s : State) : Option Int := s.own.orElse fun _ => s.parent

def State.active (s : State) : Bool :=
  s.field.isSome && !s.mask.getD false

def State.current (s : State) : Int :=
  if s.active then s.field.getD 0 else s.lexical

def State.assign (s : State) (e : Formula) : State :=
  let n := e.eval s.current 0
  if s.active then {s with own := some n} else {s with lexical := n}

def State.log (s : State) (e : Formula) : List Event :=
  if s.active then [.define 2 key (.big (e.eval s.current 0))] else []

def State.run (s : State) : List Formula → State
  | [] => s
  | e :: es => (s.assign e).run es

def State.events (s : State) : List Formula → List Event
  | [] => []
  | e :: es => s.log e ++ (s.assign e).events es

theorem State.preserves (s : State) (e : Formula) :
    (s.assign e).active = s.active ∧ (s.assign e).field.isSome = s.field.isSome ∧
    (s.assign e).parent = s.parent ∧ (s.assign e).mask = s.mask := by
  rcases s with ⟨x,own,parent,mask⟩
  cases own <;> cases parent <;> cases mask with
  | none => all_goals exact ⟨rfl,rfl,rfl,rfl⟩
  | some bit => all_goals cases bit <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem State.shadow (s : State) (e : Formula) (found : s.active = true) :
    (s.assign e).lexical = s.lexical ∧ (s.assign e).own = some (e.eval s.current 0) := by
  simp [assign,found]

theorem State.outer (s : State) (e : Formula) (hidden : s.active = false) :
    (s.assign e).lexical = e.eval s.lexical 0 ∧ (s.assign e).own = s.own := by
  simp [assign,current,hidden]

-- Heap locations 2, 3 and 4 are private to this invocation. Installing
-- inactive cells leaves their contents unreachable.
def maskKey : Key := .sym 0

private def data (v : Val) : Descriptor := ⟨.data v true, true, true⟩

private def fieldProps : Option Int → List (Key × Descriptor)
  | none => []
  | some n => [(key, data (.big n))]

def State.object (s : State) : Obj :=
  { proto := s.parent.map fun _ => 3
    props := (if s.mask.isSome then [(maskKey, data (.ref 4))] else []) ++ fieldProps s.own }

def State.heap (s : State) (h : Heap) : Heap :=
  let blocked : Obj := {props := [(key, data (.prim (.bool (s.mask.getD false))))]}
  let proto : Obj := {props := fieldProps s.parent}
  put (put (put h 4 blocked) 3 proto) 2 s.object

theorem State.frame (s : State) (h : Heap) (r : Ref) (outside : r < 2 ∨ 4 < r) :
    s.heap h r = h r := by
  have a : r ≠ 2 := by rintro rfl; exact absurd outside (by decide)
  have b : r ≠ 3 := by rintro rfl; exact absurd outside (by decide)
  have c : r ≠ 4 := by rintro rfl; exact absurd outside (by decide)
  simp [heap,a,b,c]

-- Object Environment Record HasBinding first asks HasProperty. A
-- missing property must bypass the unscopables read entirely.
def hasProperty (h : Heap) : Nat → Ref → Bool
  | 0, _ => false
  | fuel + 1, r => ((h r).own key).isSome || (h r).proto.any (hasProperty h fuel)

def hasBinding : Action Bool := do
  let h ← current
  if !hasProperty h 2 2 then return false
  let unscopables ← ordinaryGet noHooks 2 2 maskKey (.ref 2)
  match unscopables with
  | .ref obj =>
    let marked ← ordinaryGet noHooks 1 obj key unscopables
    return !marked.truth
  | _ => return true

def lookup : Action Val := ordinaryGet noHooks 2 2 key (.ref 2)

def write (n : Int) : Action Bool :=
  ordinarySet noHooks 2 2 key (.big n) (.ref 2)

def step (e : Formula) (lexical : Int) : Action Int := do
  if ← hasBinding then
    let .prim (.big n) ← lookup | unsupported
    let .true ← write (e.eval n 0) | unsupported
    return lexical
  else
    return e.eval lexical 0

def execute : List Formula → Int → Action Int
  | [], n => ret n
  | e :: es, n => step e n >>= execute es

set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

theorem resolved (s : State) (h : Heap) :
    hasBinding (s.heap h) = some ⟨s.heap h, .ok s.active, []⟩ := by
  rcases s with ⟨x,own,parent,mask⟩
  cases own <;> cases parent <;> cases mask <;> rfl'

theorem read_field (s : State) (h : Heap) :
    lookup (s.heap h) =
      some ⟨s.heap h, .ok ((s.field.map Val.big).getD .undef), []⟩ := by
  rcases s with ⟨x,own,parent,mask⟩
  cases own <;> cases parent <;> cases mask <;> rfl'

private theorem heap_write (s : State) (n : Int) (h : Heap) :
    put (s.heap h) 2 ({s with own := some n} : State).object =
      ({s with own := some n} : State).heap h := by
  funext i
  by_cases same : i = 2
  · subst i
    simp [State.heap]
  · simp [State.heap,same]

theorem write_field (s : State) (h : Heap) (n : Int) :
    write n (s.heap h) = some ⟨({s with own := some n} : State).heap h, .ok true,
      [.define 2 key (.big n)]⟩ := by
  rw [← heap_write]
  rcases s with ⟨x,own,parent,mask⟩
  cases own <;> cases parent <;> cases mask <;> rfl'

theorem stepped (s : State) (h : Heap) (e : Formula) :
    step e s.lexical (s.heap h) =
      some ⟨(s.assign e).heap h, .ok (s.assign e).lexical, s.log e⟩ := by
  cases found : s.active with
  | false =>
    simp [State.assign,State.log,State.current,found]
    apply bind_ok (resolved s h)
    simp only [found,Bool.false_eq_true,ite_false]
    rfl
  | true =>
    have active := found
    rw [State.active, Bool.and_eq_true] at active
    have present := active.1
    obtain ⟨n,prop⟩ := Option.isSome_iff_exists.mp present
    have visible := read_field s h
    simp [prop] at visible
    simp [State.assign,State.log,State.current,found,prop]
    apply bind_ok (resolved s h)
    simp only [found,ite_true]
    apply bind_ok visible
    apply bind_ok (ys := []) (write_field s h (e.eval n 0))
    rfl

theorem executed (s : State) (h : Heap) (es : List Formula) :
    execute es s.lexical (s.heap h) =
      some ⟨(s.run es).heap h, .ok (s.run es).lexical, s.events es⟩ := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    exact bind_ok (stepped s h e) (ih (s.assign e))

end ECMA.Objects.WithEnv
