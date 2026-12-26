import AsyncGeneratorRead

/- For a closed generator every await of a primitive schedules one job
   whose successful continuation receives that same primitive. Relate
   the real asynchronous body to a synchronous projection at every
   suspension. Explicit awaits remain in the source and execution. -/
namespace ECMA.AsyncGenerators.Projection
open Objects
open Generators (Request Reply Exit Code Operand History Resumes)
open Promises (Outcome)

def input : Request → Input
  | .next v => .next v
  | .return v => .returned v
  | .throw v => .raised (.thrown v)

inductive Aligned : Body → Generators.Body → Prop where
  | finish : Aligned (.finish e) (.finish e)
  | pause (all : ∀ q, BasicRequest q → Aligned (k (input q)) (g q)) :
      Aligned (.pause v k) (.pause v g)
  | wait (next : Aligned (k (.ok (.prim v))) b) : Aligned (.wait (.prim v) k) b

section
variable {a c : Body} {b d : Generators.Body}

theorem Aligned.bindExit (ok : Aligned a b)
    {k : Exit → Body} {g : Exit → Generators.Body} (all : ∀ e, Aligned (k e) (g e)) :
    Aligned (a.bindExit k) (b.bindExit g) := by
  induction ok with
  | finish => exact all _
  | pause _ ih => exact .pause ih
  | wait _ ih => exact .wait ih

theorem Aligned.followedBy (left : Aligned a b) (right : Aligned c d) :
    Aligned (a.followedBy c) (b.followedBy d) := by
  refine left.bindExit ?_
  intro e
  cases e with
  | normal => exact right
  | returned | raised => exact .finish

theorem Aligned.tryFinally (main : Aligned a b) (cleanup : Aligned c d) :
    Aligned (a.tryFinally c) (b.tryFinally d) := by
  refine main.bindExit (fun _ => cleanup.bindExit ?_)
  intro e
  cases e <;> exact .finish

theorem Aligned.ret (v : Primitive.Value) :
    Aligned (.ret (.prim v)) (.ret (.prim v)) := .wait .finish

theorem Aligned.yield (v : Primitive.Value) {k : Val → Body} {f : Val → Generators.Body}
    (all : ∀ n, Aligned (k (.prim n)) (f (.prim n))) :
    Aligned (.yield (.prim v) k) (.yield (.prim v) f) := by
  refine .wait (.pause ?_)
  intro q basic
  cases basic with
  | next => exact all _
  | ret | raise => exact .finish

theorem operand_aligned (x : Int) (sent : Primitive.Value) (v : Operand)
    {k : Val → Body} {g : Val → Generators.Body}
    (all : ∀ n, Aligned (k (.prim n)) (g (.prim n))) :
    Aligned (operand x (.prim sent) k v) (g (v.eval x (.prim sent))) := by
  induction v generalizing k with
  | bigint | received => exact all _
  | awaited v ih =>
    exact ih (k := fun val => .awaitValue val k) (fun n => .wait (all n))

-- This relation holds for the complete current GeneratorRead body
-- language, including sent-dependent branches and re-yielded values.
theorem lower_aligned (x : Int) (sent : Primitive.Value) (code : Code) :
    Aligned (lower x (.prim sent) code) (code.body x (.prim sent)) := by
  induction code generalizing sent with
  | done => exact .finish
  | emit v tail ih =>
    rw [lower,Code.body]
    exact operand_aligned x sent v
      (k := fun a => .yield a fun _ => lower x (.prim sent) tail)
      (g := fun a => .yield a fun _ => tail.body x (.prim sent)) (fun a => .yield a fun _ => ih sent)
  | receive _ v tail ih =>
    rw [lower,Code.body]
    exact operand_aligned x sent v (k := fun a => .yield a fun b => lower x b tail)
      (g := fun a => .yield a fun b => tail.body x b) (fun a => .yield a ih)
  | ret =>
    rw [lower,Code.body]
    exact operand_aligned _ _ _ (g := Generators.Body.ret) Aligned.ret
  | retYield =>
    rw [lower,Code.body]
    exact operand_aligned _ _ _ (g := fun a => .yield a .ret) (fun a => .yield a Aligned.ret)
  | raise =>
    rw [lower,Code.body]
    exact operand_aligned _ _ _ (g := fun a => .raise (.thrown a)) (fun _ => .finish)
  | branch test yes no tail y n rest =>
    rw [lower,Code.body]
    apply operand_aligned _ _ _ (g := fun a =>
      (Generators.Body.branch a (yes.body x (.prim sent)) (no.body x (.prim sent))).followedBy
        (tail.body x (.prim sent)))
    intro a
    rw [Generators.Body.branch]
    split
    · exact (y sent).followedBy (rest sent)
    · exact (n sent).followedBy (rest sent)
  | protect _ _ _ main cleanup rest =>
    exact ((main sent).tryFinally (cleanup sent)).followedBy (rest sent)

end

def closedBody : Request → Generators.Body
  | .next _ => .done
  | .return v => .ret v
  | .throw v => .raise (.thrown v)

def entered : Generators.State → Request → Generators.Body
  | .suspendedStart b, .next _ => b
  | .suspendedYield g, q => g q
  | _, q => closedBody q

theorem entered_eq {sync : Generators.State} (idle : sync ≠ .executing)
    (q : Request) (h : Heap) :
    Generators.resume sync q h = (Generators.advance (entered sync q) h).map Generators.Segment.step := by
  cases sync with
  | executing => contradiction
  | suspendedYield => rfl
  | suspendedStart | completed => cases q <;> rfl

inductive Matches : Work → Generators.Body → Prop where
  | body (ok : Aligned a b) : Matches (.body a) b
  | ret : Matches (.awaitReturn (.prim v)) (.ret (.prim v))

theorem matches_closed {q : Request} (basic : BasicRequest q) :
    Matches (drain q) (closedBody q) := by
  cases basic with
  | ret => exact .ret
  | next | raise => exact .body .finish

theorem matches_initial {a : Body} {b : Generators.Body} (ok : Aligned a b)
    {q : Request} (basic : BasicRequest q) :
    Matches (initial a q) (entered (.suspendedStart b) q) := by
  cases basic with
  | next => exact .body ok
  | ret => exact .ret
  | raise => exact .body .finish

theorem matches_resume {k : Input → Body} {g : Request → Generators.Body}
    (all : ∀ q, BasicRequest q → Aligned (k (input q)) (g q))
    {q : Request} (basic : BasicRequest q) :
    Matches (unwrap k q) (entered (.suspendedYield g) q) := by
  have ok := all q basic
  cases basic with
  | next | raise => exact .body ok
  | ret => exact .body (.wait ok)

inductive Rest : After → Generators.State → Prop where
  | done : Rest .completed .completed
  | suspended (all : ∀ q, BasicRequest q → Aligned (k (input q)) (g q)) :
      Rest (.yielded k) (.suspendedYield g)

theorem Rest.resume {after : After} {sync : Generators.State} (rest : Rest after sync)
    {q : Request} (basic : BasicRequest q) :
    Matches (after.resume q) (entered sync q) := by
  cases rest with
  | done => exact matches_closed basic
  | suspended all => exact matches_resume all basic

inductive Corresponding (b : Generators.Body) : Boundary → Prop where
  | ready {sync : Generators.State} {reply : Reply} {next : After}
      (advance : ∀ h, (Generators.advance b h).map Generators.Segment.step =
        some ⟨sync,h,reply,[]⟩) (after : Rest next sync) :
      Corresponding b (.ready reply next)
  | waiting (aligned : Aligned (Closed.continuation v k) b) :
      Corresponding b (.awaiting (.prim v) k)

theorem Matches.boundary {w : Work} {b : Generators.Body} (ok : Matches w b)
    (world : Promises.State) :
    ∃ boundary, advance w world = some (boundary,world) ∧ Corresponding b boundary := by
  cases ok with
  | ret => exact ⟨_,rfl,.waiting .finish⟩
  | body aligned =>
    cases aligned with
    | finish => exact ⟨_,rfl,.ready (fun _ => rfl) .done⟩
    | pause all => exact ⟨_,rfl,.ready (fun _ => rfl) (.suspended all)⟩
    | wait next => exact ⟨_,rfl,.waiting next⟩

end ECMA.AsyncGenerators.Projection
