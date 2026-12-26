import Request

/- Clients can choose the next function, branch or stop after observing
   each result. Continuations can also reuse any earlier result. The tree
   is well founded, with no uniform depth bound required. -/
namespace Source
open Comparison Scalar

inductive Client where
  | done (result : Datum)
  | ask (query : Request) (resume : Datum → Client)

namespace Client

abbrev History := List (Request × Datum)

def run (a : Version) : Client → Option (History × Datum)
  | .done v => some ([], v)
  | .ask q f => do
    let x ← q.answer a
    let (events, result) ← run a (f x)
    some ((q, x) :: events, result)

-- All typed responses must lead to well-typed continuations. Checking a
-- client does not require knowing in advance which branch will run.
inductive Typed (a : Version) (output : Kind) : Client → Prop where
  | done {v : Datum} (valid : Inputs [output] [v]) : Typed a output (.done v)
  | ask {q : Request} {k : Kind} {f : Datum → Client} (ready : q.Ready a k)
      (rest : ∀ x, Inputs [k] [x] → Typed a output (f x)) : Typed a output (.ask q f)

-- The proposed history is checked solely against signatures, contracts
-- and predicate target types. It contains both arguments and answers.
def Trace (a : Version) : Client → History → Datum → Prop
  | .done v, events, result => events = [] ∧ v = result
  | .ask q f, events, result => ∃ k x rest, events = (q, x) :: rest ∧
      q.Ready a k ∧ Inputs [k] [x] ∧ q.Specifies a x ∧ Trace a (f x) rest result

variable {a b : Version} {c : Client} {output : Kind} {events : History} {y : Datum}

theorem Typed.total (va : Verified a) (typed : Typed a output c) :
    ∃ history result, run a c = some (history, result) ∧ Inputs [output] [result] ∧
      Trace a c history result := by
  induction typed with
  | done valid => exact ⟨_, _, rfl, valid, rfl, rfl⟩
  | @ask q k f ready _ ih =>
    obtain ⟨x, answer, valid, spec⟩ := ready.total va
    obtain ⟨events, y, ran, typed, trace⟩ := ih x valid
    refine ⟨_, y, ?_, typed, k, x, events, rfl, ready, valid, spec, trace⟩
    simp only [run, answer, Option.bind_eq_bind, Option.bind_some, ran]

theorem Trace.executed (unique : UniquelySpecified a.text)
    (read : declarationsOf a.text = some a.ds) (trace : Trace a c events y) :
    run a c = some (events, y) := by
  induction c generalizing events with
  | done =>
    obtain ⟨rfl, rfl⟩ := trace
    rfl
  | ask q f ih =>
    obtain ⟨k, x, rest, rfl, ready, valid, spec, tail⟩ := trace
    have answer := (ready.exact unique read valid).mp spec
    simp only [run, answer, Option.bind_eq_bind, Option.bind_some, ih x tail]

theorem Typed.exact (unique : UniquelySpecified a.text)
    (read : declarationsOf a.text = some a.ds) (typed : Typed a output c) :
    Trace a c events y ↔ run a c = some (events, y) := by
  refine ⟨Trace.executed unique read, ?_⟩
  obtain ⟨vs, v, ran, _, trace⟩ := typed.total ⟨unique.1, read⟩
  intro h
  have eq := Option.some.inj (ran.symm.trans h)
  cases eq
  exact trace

theorem Typed.transfer (va : Verified a) (vb : Verified b) (incl : Includes a b)
    (typed : Typed a output c) : Typed b output c ∧ run a c = run b c := by
  induction typed with
  | done valid => exact ⟨.done valid, rfl⟩
  | ask ready _ ih =>
    obtain ⟨next, same⟩ := ready.transfer va vb incl
    obtain ⟨x, answer, valid, _⟩ := ready.total va
    refine ⟨.ask next (fun w hw => (ih w hw).1), ?_⟩
    simp only [run, ← same, answer, Option.bind_eq_bind, Option.bind_some, (ih x valid).2]

end Client

variable {a b : Version} {c : Client} {output : Kind}

theorem Equivalent.client (h : Equivalent a.text b.text)
    (one : declarationsOf a.text = some a.ds) (two : declarationsOf b.text = some b.ds)
    (typed : Client.Typed a output c) :
    Client.Typed b output c ∧ Client.run a c = Client.run b c := by
  obtain ⟨va, vb, incl⟩ := h.includes one two
  exact typed.transfer va vb incl

theorem Equivalent.traces (h : Equivalent a.text b.text)
    (one : declarationsOf a.text = some a.ds) (two : declarationsOf b.text = some b.ds)
    (old : UniquelySpecified a.text) (new : UniquelySpecified b.text)
    (typed : Client.Typed a output c) {events : Client.History} {y : Datum} :
    Client.Trace a c events y ↔ Client.Trace b c events y := by
  obtain ⟨other, same⟩ := h.client one two typed
  rw [typed.exact old one, other.exact new two, same]

end Source
