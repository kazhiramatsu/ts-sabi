import GeneratorRead

/- One input is received at the first suspension. Later yields may use
   that value and the initial argument. Their own resumption values are
   ignored. This lets us state a two-input contract over every sequence
   of next calls, including those that end before the return. Other
   operations, such as throw and return injected by an iterator client,
   remain separate from the body's own ReturnStatement. -/
namespace ECMA.Generators.Returns
open Objects

structure Trace where
  values : List Val
  exit : Exit

def Trace.push (v : Val) (t : Trace) : Trace := ⟨v :: t.values,t.exit⟩

-- Remaining continuations do not depend on later next arguments.
inductive Independent : Body → Prop where
  | finish : Independent (.finish e)
  | pause {k : Request → Body} {value : Val} (same : ∀ v, k (.next v) = k (.next .undef))
      (tail : Independent (k (.next .undef))) : Independent (.pause value k)

section
variable {b c : Body} {code : Code}

theorem Independent.bindExit (ok : Independent b) (k : Exit → Body)
    (after : ∀ e, Independent (k e)) : Independent (b.bindExit k) := by
  induction ok with
  | finish => exact after _
  | pause same _ ih =>
    rw [Body.bindExit]
    exact .pause (fun v => congrArg (fun d => d.bindExit k) (same v)) ih

theorem Independent.followedBy (ok : Independent b) (later : Independent c) :
    Independent (b.followedBy c) := by
  apply ok.bindExit
  intro e
  cases e
  · exact later
  · exact .finish
  · exact .finish

theorem Independent.tryFinally (ok : Independent b) (later : Independent c) :
    Independent (b.tryFinally c) := by
  apply ok.bindExit
  intro saved
  apply later.bindExit
  intro e
  cases e <;> exact .finish

def ignores : Code → Bool
  | .done | .ret _ | .raise _ => true
  | .emit _ tail => ignores tail
  | .branch _ yes no tail => ignores yes && ignores no && ignores tail
  | .protect main cleanup tail => ignores main && ignores cleanup && ignores tail
  | .receive .. | .retYield _ => false

def accepts : Code → Bool
  | .receive _ _ tail | .emit _ tail => ignores tail
  | .retYield _ => true
  | _ => false

theorem independent (ok : ignores code = true) (x : Int) (sent : Val) :
    Independent (code.body x sent) := by
  induction code with
  | done | ret | raise => exact .finish
  | emit _ _ ih => exact .pause (fun _ => rfl) (ih ok)
  | receive | retYield => contradiction
  | branch test yes no rest y n r =>
    simp only [ignores,Bool.and_eq_true] at ok
    rw [Code.body,Body.branch]
    split
    · exact (y ok.1.1).followedBy (r ok.2)
    · exact (n ok.1.2).followedBy (r ok.2)
  | protect main cleanup rest m c r =>
    simp only [ignores,Bool.and_eq_true] at ok
    exact ((m ok.1.1).tryFinally (c ok.1.2)).followedBy (r ok.2)

def collect : Body → Option Trace
  | .finish e => some ⟨[],e⟩
  | .pause v k => (collect (k (.next .undef))).map (Trace.push v)
  | .action .. => none

theorem Independent.total (ok : Independent b) : ∃ t, collect b = some t := by
  induction ok with
  | finish => exact ⟨_,rfl⟩
  | pause _ _ ih =>
    obtain ⟨_,found⟩ := ih
    rw [collect,found,Option.map_some]
    exact ⟨_,rfl⟩

def summarize (sent : Int) : Body → Option Trace
  | .pause v k => (collect (k (.next (.big sent)))).map (Trace.push v)
  | _ => none

inductive Describes (sent : Int) : Body → Trace → Prop where
  | start (ok : Independent (k (.next (.big sent))))
      (result : collect (k (.next (.big sent))) = some t) :
      Describes sent (.pause v k) (t.push v)

theorem Describes.found {t : Trace} {sent : Int} (desc : Describes sent b t) :
    summarize sent b = some t := by
  cases desc with
  | start _ result => rw [summarize,result,Option.map_some]

theorem Describes.nonempty {t : Trace} {sent : Int} (desc : Describes sent b t) :
    t.values ≠ [] := by cases desc; simp [Trace.push]

theorem describe (ok : accepts code = true) (x sent : Int) :
    ∃ t, Describes sent (code.body x .undef) t := by
  cases code with
  | receive _ _ tail =>
    have next := independent (code := tail) ok x (.big sent)
    obtain ⟨_,found⟩ := next.total
    exact ⟨_,.start next found⟩
  | emit _ tail =>
    have next := independent (code := tail) ok x .undef
    obtain ⟨_,found⟩ := next.total
    exact ⟨_,.start next found⟩
  | retYield => exact ⟨_,.start .finish rfl⟩
  | _ => contradiction

end

def yielded (v : Val) : Reply := .ok ⟨v,false⟩

def replies (values : List Val) (exit : Exit) : Nat → List Reply
  | 0 => []
  | n+1 => match values with
    | [] => exit.reply :: List.replicate n (closed (.next .undef))
    | v :: rest => yielded v :: replies rest exit n

def Trace.replies (t : Trace) := Returns.replies t.values t.exit

def Trace.full (t : Trace) := t.values.map yielded ++ [t.exit.reply]

theorem replies_complete (values : List Val) (e : Exit) :
    replies values e (values.length+1) = values.map yielded ++ [e.reply] := by
  induction values with
  | nil => rfl
  | cons v vs ih => simp [replies,ih]

theorem Trace.complete (t : Trace) : t.replies (t.values.length+1) = t.full :=
  replies_complete _ _

theorem terminal_member (values : List Val) (e : Exit) :
    (.ok ⟨.big y,true⟩ : Reply) ∈ replies values e n → e = .returned (.big y) := by
  induction n generalizing values with
  | zero => simp [replies]
  | succ n ih =>
    cases values with
    | nil =>
      intro mem
      rcases List.mem_cons.mp mem with eq | padding
      · cases e <;> cases eq; rfl
      · have impossible := (List.mem_replicate.mp padding).2
        cases impossible
    | cons v vs =>
      intro mem
      rcases List.mem_cons.mp mem with eq | later
      · cases eq
      · exact ih _ later

theorem Trace.last (t : Trace) : t.full.getLast? = some t.exit.reply := by simp [full]

end ECMA.Generators.Returns
