import ObjectClass
import ObjectScriptCore
import ObjectLocalSpec

/- ECMA-262 (2025) §§13.3.6, 15.7. A method call looks up the
   function before evaluating its argument. The result of each call
   is the receiver for the next one. The TypeScript this return type
   is checked against actual receiver identity throughout the chain. -/
namespace ECMA.Objects.Fluent
open Script (Linear constant number)

def realm : ClassRealm := ⟨0,1⟩
def baseRefs : ClassRefs := ⟨2,3⟩
def derivedRefs : ClassRefs := ⟨4,5⟩
def receiver : Ref := 10
def brand := (PrivateScope.mk 0 [[110]]).name [110]
def addKey : Key := .str [97,100,100]
def twiceKey : Key := .str [116,119,105,99,101]
def valueKey : Key := .str [118,97,108,117,101]

-- Only the closed class installation supplies callable references.
-- A primitive method value is non-callable. Argument evaluation
-- precedes that error, including any earlier committed side effects.
def applyMethod (hooks : Hooks) (self : Ref) (argument : Val) : Val → Action Val
  | .ref fn => call hooks fn (.ref self) [argument]
  | .prim _ => typeError

def invoke (hooks : Hooks) (self : Ref) (key : Key) (arg : Action Val) : Action Val := do
  let method ← ordinaryGet hooks 3 self key (.ref self)
  let value ← arg
  applyMethod hooks self value method

def chained (hooks : Hooks) (base : Action Val) (key : Key) (arg : Action Val) :
    Action Val := do
  let .ref self ← base | unsupported
  invoke hooks self key arg

variable {s t u : Heap} {xs ys : List Event} {hooks : Hooks} {self : Ref} {arg : Action Val}
    {base : Action Val} {key : Key} {failure : Abrupt} {method value : Val}

theorem receiver_error (bad : base s = some ⟨t, .error failure, xs⟩) :
    chained hooks base key arg s = some ⟨t, .error failure, xs⟩ :=
  bind_error bad _

theorem lookup_error
    (bad : ordinaryGet hooks 3 self key (.ref self) s = some ⟨t, .error failure, xs⟩) :
    invoke hooks self key arg s = some ⟨t, .error failure, xs⟩ :=
  bind_error bad _

theorem argument_error
    (got : ordinaryGet hooks 3 self key (.ref self) s = some ⟨t, .ok method, xs⟩)
    (bad : arg t = some ⟨u, .error failure, ys⟩) :
    invoke hooks self key arg s = some ⟨u, .error failure, xs ++ ys⟩ :=
  bind_ok got (bind_error bad _)

theorem not_callable {v : Primitive.Value}
    (got : ordinaryGet hooks 3 self key (.ref self) s = some ⟨t, .ok (.prim v), xs⟩)
    (done : arg t = some ⟨u, .ok value, ys⟩) :
    invoke hooks self key arg s = some ⟨u, .error (.error .typeError), xs ++ ys⟩ := by
  apply bind_ok got
  have stop := bind_ok (next := fun a => applyMethod hooks self a (.prim v))
    (r := .error (.error .typeError)) (u := u) (ys := []) done rfl
  simpa only [List.append_nil] using stop

theorem invoke_order {fn : Ref} {final : Heap} {result : Except Abrupt Val} {zs : List Event}
    (got : ordinaryGet hooks 3 self key (.ref self) s = some ⟨t, .ok (.ref fn), xs⟩)
    (done : arg t = some ⟨u, .ok value, ys⟩)
    (ran : hooks fn (.ref self) [value] u = some ⟨final, result, zs⟩) :
    invoke hooks self key arg s =
      some ⟨final, result, xs ++ (ys ++ .call fn (.ref self) [value] :: zs)⟩ :=
  bind_ok got (bind_ok done (call_result ran))

def parentMethods : Hooks
  | 6, self, [delta] => do
    let .prim (.big n) ← privateGet Locals.noHooks self brand | unsupported
    let .prim (.big d) := delta | unsupported
    privateSet Locals.noHooks self brand (.big (n + d))
    ret self
  | 7, self, [] => privateGet Locals.noHooks self brand
  | _, _, _ => unsupported

def methods : Hooks
  | 8, self, [v] =>
    chained parentMethods (chained parentMethods (ret self) addKey (ret v)) addKey (ret v)
  | fn, self, args => parentMethods fn self args

def installBase (s : Heap) : Heap :=
  let r := baseRefs.prototype
  let obj := (s r).define addKey ⟨.data (.ref 6) true, false, true⟩
  put s r (obj.define valueKey ⟨.accessor (some 7) none, false, true⟩)

def installDerived (s : Heap) : Heap :=
  let r := derivedRefs.prototype
  put s r ((s r).define twiceKey ⟨.data (.ref 8) true, false, true⟩)

def publish (install : Heap → Heap) : Action Unit :=
  fun s => some ⟨install s, .ok (), []⟩

def construct (initial : Int) : Action Ref := do
  let parent ← defineClass methods realm baseRefs .base []
    (prepared [(brand, .field (.big initial))])
  publish installBase
  let child ← defineClass methods realm derivedRefs (.subclass baseRefs) [] []
  publish installDerived
  let ctors : Constructors := fun fn =>
    if fn == baseRefs.ctor then some parent
    else if fn == derivedRefs.ctor then some child
    else none
  defaultConstruct methods ctors receiver derivedRefs 2 derivedRefs.ctor

def linked (s : Heap) : Heap :=
  let parent := installBase (linkClass s realm baseRefs .base)
  installDerived (linkClass parent realm derivedRefs (.subclass baseRefs))

def instanceObj (n : Int) : Obj :=
  {proto := some derivedRefs.prototype, privates := [(brand, .field (.big n))]}

def state (s : Heap) (n : Int) := put (linked s) receiver (instanceObj n)

theorem constructed (s : Heap) (initial : Int) :
    construct initial s = some ⟨state s initial, .ok receiver, [.privateAdd receiver brand]⟩ := by
  have same : put (newInstance (linked s) receiver derivedRefs) receiver (instanceObj initial) =
      state s initial := by
    funext r
    by_cases h : r = receiver <;> simp [newInstance, state, put, h]
  rw [← same]
  rfl'

def getter (self : Ref) := ordinaryGet methods 3 self valueKey (.ref self)

theorem read_state (s : Heap) (n : Int) :
    getter receiver (state s n) =
      some ⟨state s n, .ok (.big n), [.call 7 (.ref receiver) []]⟩ := by rfl'

theorem inherited (s : Heap) (n : Int) :
    ordinaryGet methods 3 receiver addKey (.ref receiver) (state s n) =
      some ⟨state s n, .ok (.ref 6), []⟩ := by rfl'

theorem own_method (s : Heap) (n : Int) :
    ordinaryGet methods 3 receiver twiceKey (.ref receiver) (state s n) =
      some ⟨state s n, .ok (.ref 8), []⟩ := by rfl'

def addTrace (n delta : Int) : List Event :=
  [.call 6 (.ref receiver) [.big delta], .privateSet receiver brand (.big (n + delta))]

theorem add_body (s : Heap) (n delta : Int) :
    parentMethods 6 (.ref receiver) [.big delta] (state s n) =
      some ⟨state s (n + delta), .ok (.ref receiver),
        [.privateSet receiver brand (.big (n + delta))]⟩ := by
  have commit : put (state s n) receiver (instanceObj (n + delta)) = state s (n + delta) := by
    funext r
    by_cases h : r = receiver <;> simp [state, put, h]
  rw [← commit]
  rfl'

theorem add_call (s : Heap) (n delta : Int) :
    chained parentMethods (ret (.ref receiver)) addKey (ret (.big delta)) (state s n) =
      some ⟨state s (n + delta), .ok (.ref receiver), addTrace n delta⟩ := by
  have h : ordinaryGet parentMethods 3 receiver addKey (.ref receiver) (state s n) =
      some ⟨state s n, .ok (.ref 6), []⟩ := by rfl'
  exact invoke_order (arg := ret (.big delta)) (ys := []) h rfl (add_body s n delta)

def twiceTrace (n delta : Int) : List Event :=
  .call 8 (.ref receiver) [.big delta] :: (addTrace n delta ++ addTrace (n+delta) delta)

theorem twice_body (s : Heap) (n delta : Int) :
    methods 8 (.ref receiver) [.big delta] (state s n) =
      some ⟨state s (n + delta + delta), .ok (.ref receiver),
        addTrace n delta ++ addTrace (n+delta) delta⟩ :=
  bind_ok (add_call s n delta) (add_call s (n+delta) delta)

-- Every occurrence of item.value is an actual getter call, evaluated
-- at the state left by the preceding method. Arithmetic is bigint-only.
def evaluate (x : Int) (r : Ref) : Locals.Expr → Action Int
  | .input => ret x
  | .value => do
    let .prim (.big n) ← getter r | unsupported
    ret n
  | .lit n => ret n
  | .add a b => do
    let l ← evaluate x r a
    let h ← evaluate x r b
    ret (l + h)
  | .sub a b => do
    let l ← evaluate x r a
    let h ← evaluate x r b
    ret (l - h)
  | .scale k a => do
    let v ← evaluate x r a
    ret (k * v)

def reads : Locals.Expr → List Event
  | .input | .lit _ => []
  | .value => [.call 7 (.ref receiver) []]
  | .add a b | .sub a b => reads a ++ reads b
  | .scale _ a => reads a

theorem evaluate_at (x n : Int) (s : Heap) (e : Locals.Expr) :
    evaluate x receiver e (state s n) =
      some ⟨state s n, .ok (e.eval x n), reads e⟩ := by
  induction e with
  | input | lit => rfl
  | value => exact bind_ok (ys := []) (read_state s n) rfl
  | add a b left right | sub a b left right =>
    apply bind_ok (ys := reads b) left
    simp [Locals.Expr.eval, Bind.bind, bindAction, right, ret]
  | scale k a ih =>
    simp [evaluate, Locals.Expr.eval, reads, Bind.bind, bindAction, ih, ret]

def argument (x : Int) (r : Ref) (e : Locals.Expr) : Action Val := do
  let n ← evaluate x r e
  ret (.big n)

theorem argument_at (x n : Int) (s : Heap) (e : Locals.Expr) :
    argument x receiver e (state s n) =
      some ⟨state s n, .ok (.big (e.eval x n)), reads e⟩ := by
  simp [argument, Bind.bind, bindAction, evaluate_at, ret]

def linear (old : Linear) : Locals.Expr → Linear
  | .input => Script.input
  | .value => old
  | .lit v => constant v
  | .add l r => (linear old l).add (linear old r)
  | .sub l r => (linear old l).sub (linear old r)
  | .scale k a => (linear old a).scale k

theorem linear_at (old : Linear) (x : Int) (e : Locals.Expr) :
    number x (linear old e) = e.eval x (number x old) := by
  induction e <;> simp_all [linear, Locals.Expr.eval]

inductive Method where
  | add | twice
  deriving DecidableEq

def Method.property : Method → Key
  | .add => addKey
  | .twice => twiceKey

def Method.result (n delta : Int) : Method → Int
  | .add => n + delta
  | .twice => n + delta + delta

def Method.trace (n delta : Int) : Method → List Event
  | .add => addTrace n delta
  | .twice => twiceTrace n delta

structure Step where
  method : Method
  arg : Locals.Expr
  deriving DecidableEq

def Step.exec (x : Int) (r : Ref) (op : Step) : Action Val :=
  invoke methods r op.method.property (argument x receiver op.arg)

def Step.result (x n : Int) (op : Step) := op.method.result n (op.arg.eval x n)
def Step.trace (x n : Int) (op : Step) := reads op.arg ++ op.method.trace n (op.arg.eval x n)

def Step.update (old : Linear) (op : Step) : Linear :=
  let delta := linear old op.arg
  match op.method with
  | .add => old.add delta
  | .twice => (old.add delta).add delta

theorem Step.update_at (old : Linear) (x : Int) (op : Step) :
    number x (op.update old) = op.result x (number x old) := by
  cases op with
  | mk method arg => cases method <;> simp [update, result, Method.result, linear_at]

theorem Step.executed (s : Heap) (n x : Int) (op : Step) :
    op.exec x receiver (state s n) =
      some ⟨state s (op.result x n), .ok (.ref receiver), op.trace x n⟩ := by
  obtain ⟨method, arg⟩ := op
  cases method with
  | add =>
    exact invoke_order (inherited s n) (argument_at x n s arg) (add_body s n (arg.eval x n))
  | twice =>
    exact invoke_order (own_method s n) (argument_at x n s arg) (twice_body s n (arg.eval x n))

def run (x : Int) (self : Val) : List Step → Action Val
  | [] => ret self
  | op :: tail => do
    let .ref r := self | unsupported
    let next ← op.exec x r
    run x next tail

def finalValue (x n : Int) : List Step → Int
  | [] => n
  | op :: tail => finalValue x (op.result x n) tail

def history (x n : Int) : List Step → List Event
  | [] => []
  | op :: tail => op.trace x n ++ history x (op.result x n) tail

def summarize (n : Linear) : List Step → Linear
  | [] => n
  | op :: tail => summarize (op.update n) tail

theorem summarize_at (x : Int) (n : Linear) (ops : List Step) :
    number x (summarize n ops) = finalValue x (number x n) ops := by
  induction ops generalizing n with
  | nil => rfl
  | cons op tail ih =>
    rw [summarize, ih, Step.update_at, finalValue]

theorem run_at (x n : Int) (ops : List Step) (s : Heap) :
    run x (.ref receiver) ops (state s n) =
      some ⟨state s (finalValue x n ops), .ok (.ref receiver), history x n ops⟩ := by
  induction ops generalizing n with
  | nil => rfl
  | cons op tail ih => exact bind_ok (op.executed s n x) (ih (op.result x n))

-- Dynamic this is retained by every prefix, including a method
-- inherited from the parent whose receiver is the derived instance.
theorem preserves_this (x n : Int) (before after : List Step) (s : Heap) :
    let mid := state s (finalValue x n before)
    run x (.ref receiver) before (state s n) =
      some ⟨mid, .ok (.ref receiver), history x n before⟩ ∧
    (mid receiver).proto = some derivedRefs.prototype ∧
    (mid derivedRefs.prototype).proto = some baseRefs.prototype ∧
    privateFind mid receiver brand = some (.field (.big (finalValue x n before))) ∧
    run x (.ref receiver) (before ++ after) (state s n) =
      (run x (.ref receiver) before >>= fun v => run x v after) (state s n) := by
  refine ⟨run_at x n before s, rfl, rfl, by rfl', ?_⟩
  have app : finalValue x n (before ++ after) = finalValue x (finalValue x n before) after ∧
      history x n (before ++ after) =
        history x n before ++ history x (finalValue x n before) after := by
    induction before generalizing n with
    | nil => exact ⟨rfl, rfl⟩
    | cons op tail ih =>
      obtain ⟨value, events⟩ := ih (op.result x n)
      simp [finalValue, history, value, events, List.append_assoc]
  rw [run_at, app.1, app.2]
  exact (bind_ok (run_at x n before s) (run_at x (finalValue x n before) after s)).symm

theorem state_frame (s : Heap) (n : Int) (r : Ref) (free : r ∉ [2,3,4,5,10]) :
    state s n r = s r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
  obtain ⟨a,b,c,d,e⟩ := free
  simp [state, linked, receiver, installBase, installDerived, linkClass, baseRefs,
    derivedRefs, put, a, b, c, d, e]

theorem wrong_receiver (s : Heap) (r : Ref) (v : Val) (absent : privateFind s r brand = none) :
    call methods 6 (.ref r) [v] s =
      some ⟨s, .error (.error .typeError), [.call 6 (.ref r) [v]]⟩ := by
  apply call_result
  have err : privateGet Locals.noHooks (.ref r) brand s =
      some ⟨s, .error (.error .typeError), []⟩ :=
    (private_wrong_brand Locals.noHooks v absent).2.1
  exact bind_error err _

structure Program where
  initial : Int
  steps : List Step
  otherwise : Option Int
  deriving DecidableEq

def result (original : Ref) (last : Val) (otherwise : Option Int) : Action Val := do
  if let some fallback := otherwise then
    if !last.same (.ref original) then return .big fallback
  let .ref r := last | unsupported
  getter r

theorem result_at (s : Heap) (n : Int) (fallback : Option Int) :
    result receiver (.ref receiver) fallback (state s n) =
      some ⟨state s n, .ok (.big n), [.call 7 (.ref receiver) []]⟩ := by
  cases fallback <;> exact read_state s n

def Program.invoke (p : Program) (x : Int) : Action Val := do
  let item ← construct p.initial
  let last ← run x (.ref item) p.steps
  result item last p.otherwise

def Program.expected (p : Program) (x : Int) := finalValue x p.initial p.steps
def Program.events (p : Program) (x : Int) : List Event :=
  .privateAdd receiver brand ::
    (history x p.initial p.steps ++ [.call 7 (.ref receiver) []])
def Program.finish (p : Program) (s : Heap) (x : Int) : Finish Val :=
  ⟨state s (p.expected x), .ok (.big (p.expected x)), p.events x⟩

theorem Program.executed (p : Program) (s : Heap) (x : Int) :
    p.invoke x s = some (p.finish s x) :=
  bind_ok (constructed s p.initial) (bind_ok (run_at x p.initial p.steps s)
    (result_at s (p.expected x) p.otherwise))

theorem Program.frame (p : Program) (s : Heap) (x : Int) (r : Ref)
    (free : r ∉ [2,3,4,5,10]) : (p.finish s x).heap r = s r :=
  state_frame s (p.expected x) r free

theorem Program.final_private (p : Program) (s : Heap) (x : Int) :
    privateFind (p.finish s x).heap receiver brand = some (.field (.big (p.expected x))) ∧
    ((p.finish s x).heap receiver).proto = some derivedRefs.prototype := by
  exact ⟨by rfl', rfl⟩

abbrev Observation := Locals.Observation

structure File where
  name : Ident
  input : Ident
  parent : Ident
  derived : Ident
  baseArg : Ident
  childArg : Ident
  item : Ident
  alias : Option Ident
  program : Program
  clauses : List Locals.Clause
  deriving DecidableEq

def File.decision (f : File) : Locals.File :=
  let v := summarize (constant f.program.initial) f.program.steps
  let e := Locals.Expr.add (.lit v.base) (.scale v.slope .input)
  ⟨f.name, some f.input, .ordinary (.literal none e), f.clauses⟩

def File.observe (f : File) (x : Int) := f.decision.observe x
def File.holds (f : File) (o : Observation) := f.clauses.all (Locals.Clause.eval o)
def File.counterexample (f : File) := f.decision.counterexample
def File.verify (f : File) := f.decision.verify

theorem File.verify_iff (f : File) : f.verify = true ↔ ∀ x, f.holds (f.observe x) = true :=
  f.decision.verify_iff

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) : o = f.observe o.input ∧ f.holds o = false :=
  Locals.File.counterexample_correct hit

theorem File.observation (f : File) (x : Int) :
    f.observe x = ⟨x, f.program.expected x⟩ := by
  let v := summarize (constant f.program.initial) f.program.steps
  have value : number x v = f.program.expected x := by
    simp [v, summarize_at, Program.expected]
  change Locals.Observation.mk x (v.base + v.slope * x) = _
  rw [Int.mul_comm v.slope]
  exact congrArg (Locals.Observation.mk x) value

end ECMA.Objects.Fluent
