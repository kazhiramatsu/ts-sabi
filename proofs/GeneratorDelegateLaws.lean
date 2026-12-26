import GeneratorDelegate

/- Local laws for the synchronous iterator protocol. The heap after
   each getter or callback is the heap seen by the following operation. -/
namespace ECMA.GeneratorDelegate
open Objects
open Generators (Request Exit)

variable {host : Host} {c : Cursor} {h h₁ h₂ : Objects.Heap} {xs ys : List Objects.Event}
    {obj method source : Ref} {v arg done : Val} {err : Abrupt} {closing : Bool}
    {br : Except Abrupt Branch}

theorem close_missing (absent :
    getMethod host c.iterator returnKey h = some ⟨h₁, .ok none, xs⟩) :
    closeAttempt host c h = some ⟨h₁,.ok (),xs⟩ := by
  simp [closeAttempt, Bind.bind, bindAction, absent, ret]

theorem close_call (lookup :
    getMethod host c.iterator returnKey h = some ⟨h₁, .ok (some method), xs⟩)
    (called : call host.hooks method (.ref c.iterator) [] h₁ = some ⟨h₂,.ok (.ref obj),ys⟩) :
    closeAttempt host c h = some ⟨h₂,.ok (),xs ++ ys⟩ := by
  simp [closeAttempt, Bind.bind, bindAction, lookup, called, ret]

theorem close_nonobject {p : Primitive.Value} (lookup :
    getMethod host c.iterator returnKey h = some ⟨h₁, .ok (some method), xs⟩)
    (called : call host.hooks method (.ref c.iterator) [] h₁ = some ⟨h₂,.ok (.prim p),ys⟩) :
    closeAttempt host c h = some ⟨h₂,.error (.error .typeError),xs ++ ys⟩ := by
  simp [closeAttempt, Bind.bind, bindAction, lookup, called, typeError, abrupt]

theorem close_getter_error (lookup :
    getMethod host c.iterator returnKey h = some ⟨h₁, .error err, xs⟩) :
    closeAttempt host c h = some ⟨h₁,.error err,xs⟩ :=
  bind_error lookup _

theorem close_call_error (lookup :
    getMethod host c.iterator returnKey h = some ⟨h₁, .ok (some method), xs⟩)
    (called : call host.hooks method (.ref c.iterator) [] h₁ = some ⟨h₂,.error err,ys⟩) :
    closeAttempt host c h = some ⟨h₂,.error err,xs ++ ys⟩ := by
  simp [closeAttempt, Bind.bind, bindAction, lookup, called]

theorem close_prior_throw {actual : Except Abrupt Unit}
    (attempt : closeAttempt host c h = some ⟨h₁,actual,xs⟩) (saved : Abrupt) :
    iteratorClose (α := α) host c (.error saved) h = some ⟨h₁,.error saved,xs⟩ := by
  rw [iteratorClose, attempt]
  rfl

theorem close_success (attempt : closeAttempt host c h = some ⟨h₁,.ok (),xs⟩) (saved : α) :
    iteratorClose host c (.ok saved) h = some ⟨h₁,.ok saved,xs⟩ := by
  rw [iteratorClose, attempt]
  rfl

theorem close_failure (attempt : closeAttempt host c h = some ⟨h₁,.error err,xs⟩) (saved : α) :
    iteratorClose host c (.ok saved) h = some ⟨h₁,.error err,xs⟩ := by
  rw [iteratorClose, attempt]
  rfl

theorem nonobject (host : Host) (c : Cursor) (closing : Bool)
    (p : Primitive.Value) (h : Objects.Heap) :
    inspect host c closing (.prim p) h = some ⟨h,.error (.error .typeError),[]⟩ := by rfl

theorem inspect_shared (got : get host obj doneKey h = some ⟨h₁,.ok done,xs⟩)
    (pending : done.truth = false) (closing : Bool) (c : Cursor) :
    inspect host c closing (.ref obj) h = some ⟨h₁,.ok (.suspended c obj),xs⟩ := by
  simp [inspect, Bind.bind, bindAction, got, pending, pure, ret]

theorem inspect_done (got : get host obj doneKey h = some ⟨h₁,.ok done,xs⟩)
    (finished : done.truth = true) (read : get host obj valueKey h₁ = some ⟨h₂,.ok v,ys⟩)
    (closing : Bool) (c : Cursor) :
    inspect host c closing (.ref obj) h = some ⟨h₂,.ok
      (if closing then .returned v else .value v),xs ++ ys⟩ := by
  cases closing <;> simp [inspect, Bind.bind, bindAction, got, finished, read, ret]

theorem inspect_done_error (failed : get host obj doneKey h = some ⟨h₁,.error err,xs⟩)
    (closing : Bool) (c : Cursor) :
    inspect host c closing (.ref obj) h = some ⟨h₁,.error err,xs⟩ := by
  simp [inspect, Bind.bind, bindAction, failed]

theorem inspect_value_error (got : get host obj doneKey h = some ⟨h₁,.ok done,xs⟩)
    (finished : done.truth = true) (failed : get host obj valueKey h₁ = some ⟨h₂,.error err,ys⟩)
    (closing : Bool) (c : Cursor) :
    inspect host c closing (.ref obj) h = some ⟨h₂,.error err,xs ++ ys⟩ := by
  simp [inspect, Bind.bind, bindAction, got, finished, failed]

theorem next_captured (next : c.nextMethod = .ref method)
    (callable : host.callable method = true) (arg : Val) :
    forward host c (.next arg) = invoke host c method arg false := by
  simp [forward, next, callable]

theorem invoke_result (called : call host.hooks method (.ref c.iterator) [arg] h =
      some ⟨h₁,.ok v,xs⟩)
    (observed : inspect host c closing v h₁ = some ⟨h₂,br,ys⟩) :
    invoke host c method arg closing h = some ⟨h₂,br,xs ++ ys⟩ :=
  bind_ok called observed

theorem invoke_error (called : call host.hooks method (.ref c.iterator) [arg] h =
      some ⟨h₁,.error err,xs⟩) (closing : Bool) :
    invoke host c method arg closing h = some ⟨h₁,.error err,xs⟩ :=
  bind_error called _

theorem return_missing (absent :
    getMethod host c.iterator returnKey h = some ⟨h₁, .ok none, xs⟩) (arg : Val) :
    forward host c (.return arg) h = some ⟨h₁,.ok (.returned arg),xs⟩ := by
  simp [forward, Bind.bind, bindAction, absent, ret]

theorem return_present (found :
    getMethod host c.iterator returnKey h = some ⟨h₁, .ok (some method), xs⟩)
    (called : invoke host c method arg true h₁ = some ⟨h₂,br,ys⟩) :
    forward host c (.return arg) h = some ⟨h₂,br,xs ++ ys⟩ := by
  simp [forward, Bind.bind, bindAction, found, called]

theorem throw_present (found :
    getMethod host c.iterator throwKey h = some ⟨h₁, .ok (some method), xs⟩)
    (called : invoke host c method arg false h₁ = some ⟨h₂,br,ys⟩) :
    forward host c (.throw arg) h = some ⟨h₂,br,xs ++ ys⟩ := by
  simp [forward, Bind.bind, bindAction, found, called]

theorem throw_getter_error (failed :
    getMethod host c.iterator throwKey h = some ⟨h₁,.error err,xs⟩) (arg : Val) :
    forward host c (.throw arg) h = some ⟨h₁,.error err,xs⟩ := by
  simp [forward, Bind.bind, bindAction, failed]

theorem throw_missing (absent :
    getMethod host c.iterator throwKey h = some ⟨h₁, .ok none, xs⟩)
    (closed : closeAttempt host c h₁ = some ⟨h₂,.ok (),ys⟩) (arg : Val) :
    forward host c (.throw arg) h = some ⟨h₂,.error (.error .typeError),xs ++ ys⟩ := by
  simp [forward, Bind.bind, bindAction, absent, close_success closed (), typeError, abrupt]

theorem throw_missing_close_failure (absent :
    getMethod host c.iterator throwKey h = some ⟨h₁, .ok none, xs⟩)
    (closed : closeAttempt host c h₁ = some ⟨h₂,.error err,ys⟩) (arg : Val) :
    forward host c (.throw arg) h = some ⟨h₂,.error err,xs ++ ys⟩ := by
  simp [forward, Bind.bind, bindAction, absent, close_failure closed ()]

theorem start_undefined (got : getIterator host source h = some ⟨h₁,.ok c,xs⟩)
    (first : forward host c (.next .undef) h₁ = some ⟨h₂,br,ys⟩) :
    beginStar host source h = some ⟨h₂,br,xs ++ ys⟩ :=
  bind_ok got first

-- The cursor contains the originally captured next method. No successful
-- suspended response can replace it, including return and throw calls.
def KeepsCursor (c : Cursor) (act : Action Branch) : Prop :=
  ∀ {h h' resumed x events}, act h = some ⟨h',.ok (.suspended resumed x),events⟩ → resumed = c

private theorem keeps_bind {first : Action α} {k : α → Action Branch}
    (all : ∀ a, KeepsCursor c (k a)) : KeepsCursor c (first >>= k) := by
  intro h h' resumed x events ran
  change bindAction first k h = _ at ran
  unfold bindAction at ran
  obtain ⟨⟨_,reply,_⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases reply with
  | error => cases ran
  | ok a =>
    obtain ⟨⟨_,_,_⟩,tail,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    exact all a tail

theorem inspect_cursor (host : Host) (c : Cursor) (closing : Bool) (v : Val) :
    KeepsCursor c (inspect host c closing v) := by
  cases v with
  | prim => intro _ _ _ _ _ ran; cases ran
  | ref x =>
    apply keeps_bind
    intro value
    split
    · intro _ _ _ _ _ ran
      cases ran
      rfl
    · apply keeps_bind
      intro a
      cases closing <;> intro _ _ _ _ _ ran <;> cases ran

theorem invoke_cursor (host : Host) (c : Cursor) (f : Ref) (arg : Val) (closing : Bool) :
    KeepsCursor c (invoke host c f arg closing) :=
  keeps_bind (fun _ => inspect_cursor _ _ _ _)

theorem forward_cursor (host : Host) (c : Cursor) (q : Request) :
    KeepsCursor c (forward host c q) := by
  cases q with
  | next =>
    rw [forward]
    split
    · split
      · exact invoke_cursor _ _ _ _ _
      · intro _ _ _ _ _ ran; cases ran
    · intro _ _ _ _ _ ran; cases ran
  | «return» =>
    apply keeps_bind
    intro method
    cases method with
    | none => intro _ _ _ _ _ ran; cases ran
    | some => exact invoke_cursor _ _ _ _ _
  | throw =>
    apply keeps_bind
    intro method
    cases method with
    | none => apply keeps_bind; intro _ _ _ _ _ _ ran; cases ran
    | some => exact invoke_cursor _ _ _ _ _

theorem get_iterator {h₃ : Objects.Heap} {zs : List Objects.Event}
    (found : getMethod host source (.sym host.iteratorSymbol) h = some ⟨h₁,.ok (some method),xs⟩)
    (called : call host.hooks method (.ref source) [] h₁ = some ⟨h₂,.ok (.ref obj),ys⟩)
    (next : get host obj nextKey h₂ = some ⟨h₃,.ok v,zs⟩) :
    getIterator host source h = some ⟨h₃,.ok ⟨obj,v⟩,xs ++ ys ++ zs⟩ := by
  simp [getIterator, Bind.bind, bindAction, found, called, next, ret]

theorem iterator_nonobject {p : Primitive.Value}
    (found : getMethod host source (.sym host.iteratorSymbol) h = some ⟨h₁,.ok (some method),xs⟩)
    (called : call host.hooks method (.ref source) [] h₁ = some ⟨h₂,.ok (.prim p),ys⟩) :
    getIterator host source h = some ⟨h₂,.error (.error .typeError),xs ++ ys⟩ := by
  simp [getIterator, Bind.bind, bindAction, found, called, typeError, abrupt]

end ECMA.GeneratorDelegate
