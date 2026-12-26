import ClosureConstructCode

namespace ECMA.Closures.Construct
open Objects

namespace Model

def plan (b : Builder) (x : Int) : Plan Builder :=
  ⟨fn b x,if b.site matches .alternate _ then bound else box,enteredArgs b x⟩

theorem reflect_plan (b : Builder) (x : Int) :
    construct b x (heap b x) = perform (host x) fresh (plan b x) (heap b x) := by
  obtain ⟨own,other,arg,site⟩ := b
  cases site with
  | ordinary v =>
    let code : Builder := ⟨own,other,arg,.ordinary v⟩
    exact dense_reflect (target := .direct (fn code x)) (nt := box)
      (args := [.big (v.eval (scope x))]) (proto := some arrayPrototype) (fuel := 2)
      (callable := (· == getter)) (hooks := hooks) rfl rfl (put_here _ _ _)
      (by change 1 < 4294967296; decide)
  | bound =>
    let code : Builder := ⟨own,other,arg,.bound⟩
    exact dense_reflect (target := .bound bound (.direct (fn code x)) (.ref ignored) (fixed code x))
      (nt := bound) (args := []) (proto := some arrayPrototype) (fuel := 2)
      (callable := (· == getter)) (hooks := hooks) rfl rfl (put_here _ _ _)
      (by change 0 < 4294967296; decide)
  | alternate v =>
    let code : Builder := ⟨own,other,arg,.alternate v⟩
    exact dense_reflect (target := .direct (fn code x)) (nt := bound)
      (args := [.big (v.eval (scope x))]) (proto := some arrayPrototype) (fuel := 2)
      (callable := (· == getter)) (hooks := hooks) rfl rfl (put_here _ _ _)
      (by change 1 < 4294967296; decide)

def afterGetter (b : Builder) (x : Int) :=
  match b.site with
  | .alternate _ => put (heap b x) counter (cell 1)
  | _ => heap b x

def finalHeap (b : Builder) (x : Int) :=
  let allocated := put (afterGetter b x) fresh {proto := some proto}
  put allocated fresh {cell (raw x b) with proto := some proto}

theorem shape (b : Builder) (x : Int) :
    (finalHeap b x fresh).proto = some proto ∧
    (finalHeap b x fresh).own key = some (Dense.data (.big (raw x b))) ∧
    (finalHeap b x ignored).own key = some (Dense.data (.big 0)) ∧
    (finalHeap b x counter).own key = some (Dense.data (.big (hits b.site))) := by
  obtain ⟨_,_,_,site⟩ := b
  cases site <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem constructs (b : Builder) (x : Int) :
    construct b x (heap b x) = some ⟨finalHeap b x,.ok fresh,events b x⟩ := by
  rw [reflect_plan]
  obtain ⟨_,_,_,site⟩ := b
  cases site <;> rfl'

theorem reads (b : Builder) (x : Int) :
    observe fresh (finalHeap b x) = some ⟨finalHeap b x,.ok (.big (raw x b + hits b.site)),[]⟩ := by
  obtain ⟨_,_,_,site⟩ := b
  cases site <;> rfl'

theorem result (b : Builder) (x : Int) :
    invoke b x = some ⟨finalHeap b x,.ok (.big (raw x b + hits b.site)),events b x⟩ := by
  simpa only [invoke,List.append_nil] using bind_ok (constructs b x) (next := observe) (reads b x)

theorem arrow_error (x : Int) (other : Bool) :
    attempt x other (arrowHeap x) = some ⟨arrowHeap x,.error (.error .typeError),[]⟩ := by
  cases other <;> rfl'

theorem arrow_caught (x : Int) (other : Bool) :
    catchArrow x other = some ⟨arrowHeap x,.ok (.big x),[]⟩ := by
  rw [catchArrow,arrow_error]
  change some (α := Finish Val) ⟨arrowHeap x,.ok (.big (x+0)),[]⟩ = _
  rw [Int.add_zero]

end Model

def Program.heap (x : Int) : Program → Heap
  | .build b => Model.finalHeap b x
  | .arrow | .arrowTarget => Model.arrowHeap x

theorem Program.executed (p : Program) (x : Int) :
    p.run x = some ⟨p.heap x,.ok (.big (p.answer x)),p.trace x⟩ := by
  cases p with
  | build b => exact Model.result b x
  | arrow => exact Model.arrow_caught x false
  | arrowTarget => exact Model.arrow_caught x true

end ECMA.Closures.Construct
