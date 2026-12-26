import Generator

/- Control-flow regressions for synchronous generator methods. A batch
   records thrown calls as replies so subsequent calls remain testable. -/
namespace ECMA.Generators.Tests
open Objects

def yielded (v : Val) : Reply := .ok ⟨v, false⟩
def finished (v : Val) : Reply := .ok ⟨v, true⟩
def thrown (v : Val) : Reply := .error (.thrown v)

def echo (first : Val) : Body := .yield first .ret

theorem exchange (h : Objects.Heap) (x first sent ignored : Val) :
    drive (.suspendedStart (echo first)) h [.next x, .next sent, .next ignored] =
      some ⟨.completed, h, [yielded first, finished sent, finished .undef], []⟩ := by rfl'

theorem before_return (h : Objects.Heap) (b : Body) (v : Val) :
    resume (.suspendedStart b) (.return v) h = some ⟨.completed, h, finished v, []⟩ := by rfl'

theorem before_throw (h : Objects.Heap) (b : Body) (v : Val) :
    resume (.suspendedStart b) (.throw v) h = some ⟨.completed, h, thrown v, []⟩ := by rfl'

def choose : Body := .yield .undef fun test => .branch test (echo test) (.ret (.bool false))

theorem choose_truthy (h : Objects.Heap) (x y : Val) (pos : x.truth = true) :
    drive (.suspendedStart choose) h [.next .undef, .next x, .next y] =
      some ⟨.completed, h, [yielded .undef, yielded x, finished y], []⟩ := by
  simp only [drive, resume, enter, choose, Body.yield, advance, Option.map_some, Segment.step,
    Option.bind_eq_bind, Option.bind_some, Body.branch, pos, ↓reduceIte]
  rfl'

theorem choose_falsy (h : Objects.Heap) (ignored : Val) :
    drive (.suspendedStart choose) h [.next ignored, .next (.big 0)] =
      some ⟨.completed, h, [yielded .undef, finished (.bool false)], []⟩ := by rfl'

-- function* g() { try { return yield first; } finally { yield cleanup; } }
def protectedBody (first cleanup : Val) : Body :=
  (echo first).tryFinally (.yield cleanup fun _ => .done)

theorem return_through_finally (h : Objects.Heap) (a b v ignored : Val) :
    drive (.suspendedStart (protectedBody a b)) h [.next .undef, .return v, .next ignored] =
      some ⟨.completed, h, [yielded a, yielded b, finished v], []⟩ := by rfl'

theorem throw_through_finally (h : Objects.Heap) (a b reason : Val) :
    drive (.suspendedStart (protectedBody a b)) h [.next .undef, .throw reason, .next .undef] =
      some ⟨.completed, h, [yielded a, yielded b, thrown reason], []⟩ := by rfl'

theorem replace_pending_return (h : Objects.Heap) (a b v reason : Val) :
    drive (.suspendedStart (protectedBody a b)) h [.next .undef, .return v, .throw reason] =
      some ⟨.completed, h, [yielded a, yielded b, thrown reason], []⟩ := by rfl'

theorem replace_pending_throw (h : Objects.Heap) (a b v reason : Val) :
    drive (.suspendedStart (protectedBody a b)) h [.next .undef, .throw reason, .return v] =
      some ⟨.completed, h, [yielded a, yielded b, finished v], []⟩ := by rfl'

def recover (first : Val) : Body :=
  (echo first).tryCatch fun
    | .thrown v => .ret v
    | err => .raise err

theorem catch_injected (h : Objects.Heap) (first reason : Val) :
    drive (.suspendedStart (recover first)) h [.next .undef, .throw reason] =
      some ⟨.completed, h, [yielded first, finished reason], []⟩ := by rfl'

-- A running method exposes its own validated callback to object code.
def reenter (q : Request) : Body :=
  .callback (fun self => do
    let iter ← self q
    pure iter.value) .ret

theorem reentry_escapes (h : Objects.Heap) (q : Request) :
    resume (.suspendedStart (reenter q)) (.next .undef) h =
      some ⟨.completed, h, .error (.error .typeError), []⟩ := by rfl'

theorem reentry_caught (h : Objects.Heap) (q : Request) (a b : Val) :
    drive (.suspendedStart ((reenter q).tryCatch fun
      | .error .typeError => echo a
      | err => .raise err)) h [.next .undef, .next b] =
      some ⟨.completed, h, [yielded a, finished b], []⟩ := by rfl'

-- A hook models an ordinary observable heap effect. Protect a yield and
-- a second write with a finalizer that emits a third write.
def key : Key := .str [120]
def update (h : Objects.Heap) (p : Ref) (v : Val) : Objects.Heap :=
  put h p {h p with props := [(key, ⟨.data v true, true, true⟩)]}

def mark (p : Ref) (v : Val) : Action Val := fun h =>
  some ⟨update h p v, .ok v, [.define p key v]⟩

def effects (p : Ref) (a cleanup : Val) : Body :=
  (Body.perform (mark p a) fun first =>
    .yield first fun sent => .perform (mark p sent) .ret).tryFinally
      (.perform (mark p cleanup) fun _ => .done)

theorem effects_normal (h : Objects.Heap) (p : Ref) (a b v : Val) :
    drive (.suspendedStart (effects p a b)) h [.next .undef, .next v] =
      some ⟨.completed, update (update (update h p a) p v) p b, [yielded a, finished v],
        [.define p key a, .define p key v, .define p key b]⟩ := by rfl'

theorem effects_throw (h : Objects.Heap) (p : Ref) (a b reason : Val) :
    drive (.suspendedStart (effects p a b)) h [.next .undef, .throw reason] =
      some ⟨.completed, update (update h p a) p b, [yielded a, thrown reason],
        [.define p key a, .define p key b]⟩ := by rfl'

theorem effects_start_return (h : Objects.Heap) (p : Ref) (a b v : Val) :
    drive (.suspendedStart (effects p a b)) h [.return v, .next .undef] =
      some ⟨.completed, h, [finished v, finished .undef], []⟩ := by rfl'

-- An unsupported action blocks execution only when reached.
theorem unsupported_later (h : Objects.Heap) (v : Val) :
    drive (.suspendedStart (.yield v (fun _ => .perform unsupported .ret))) h
      [.next .undef, .return v] = some ⟨.completed, h, [yielded v, finished v], []⟩ ∧
    drive (.suspendedStart (.yield v (fun _ => .perform unsupported .ret))) h
      [.next .undef, .next v] = none := ⟨by rfl', by rfl'⟩

-- function* outer() { const r = yield* inner; return yield r; }
def outer (inner : Body) := Body.yieldStar (.suspendedStart inner) echo

theorem forward_next (h : Objects.Heap) (a b c : Val) :
    drive (.suspendedStart (outer (echo a))) h [.next .undef, .next b, .next c] =
      some ⟨.completed, h, [yielded a, yielded b, finished c], []⟩ := by rfl'

theorem forward_throw (h : Objects.Heap) (a reason : Val) :
    drive (.suspendedStart (outer (echo a))) h [.next .undef, .throw reason] =
      some ⟨.completed, h, [yielded a, thrown reason], []⟩ := by rfl'

theorem forward_caught (h : Objects.Heap) (a reason v : Val) :
    drive (.suspendedStart (outer (recover a))) h [.next .undef, .throw reason, .next v] =
      some ⟨.completed, h, [yielded a, yielded reason, finished v], []⟩ := by rfl'

theorem forward_return (h : Objects.Heap) (a v : Val) :
    drive (.suspendedStart (outer (echo a))) h [.next .undef, .return v] =
      some ⟨.completed, h, [yielded a, finished v], []⟩ := by rfl'

-- The inner return initially produces done=false. The later next call
-- finishes the inner finally and gives the saved value to the outer yield.
theorem delegate_cleanup (h : Objects.Heap) (a b saved v : Val) :
    drive (.suspendedStart (outer (protectedBody a b))) h
      [.next .undef, .return saved, .next .undef, .next v] =
      some ⟨.completed, h, [yielded a, yielded b, yielded saved, finished v], []⟩ := by rfl'

theorem delegate_replaces (h : Objects.Heap) (a b saved later : Val) :
    drive (.suspendedStart (outer (protectedBody a b))) h
      [.next .undef, .return saved, .return later] =
      some ⟨.completed, h, [yielded a, yielded b, finished later], []⟩ := by rfl'

end ECMA.Generators.Tests
