import EquivalentCertificate

/- Use the comparison of unique.ts with versions/refactor.ts. The result
   of isText chooses whether to call magnitude before calling next.
   No indices from the replacement are used in this proof. -/
namespace Example
open Source Scalar Comparison Primitive

def test (v : Value) := Request.guard (letters "isText") v
def magnitude (x : Int) := Request.call (letters "magnitude") [.big x]
def increment (x : Datum) := Request.call (letters "next") [x]

def finish (x : Datum) := Client.ask (increment x) Client.done

def dispatch (v : Value) (x : Int) : Client :=
  .ask (test v) fun
    | .bool true => .ask (magnitude x) finish
    | _ => finish (.big x)

theorem isText_named : Named beforeFile (.guard 6) (letters "isText") := by decide +kernel
theorem magnitude_named : Named beforeFile (.pair 2 3) (letters "magnitude") := by decide +kernel
theorem next_named : Named beforeFile (.pair 0 1) (letters "next") := by decide +kernel

theorem finish_typed (x : Datum) (ok : Inputs [.big] [x]) :
    Client.Typed beforeFile .big (finish x) :=
  .ask (.call next_named Original.signature0.1 ok) (fun _ valid => .done valid)

theorem dispatch_typed (x : Int) (v : Value) (valid : v.Valid)
    (accepted : v.tag = .str ∨ v.tag = .big) : Client.Typed beforeFile .big (dispatch v x) := by
  refine .ask (.guard isText_named Original.read_guard3 valid accepted) ?_
  intro y hy
  cases hy with
  | bool b _ =>
    cases b
    · exact finish_typed (.big x) (.big x .nil)
    · exact .ask (.call magnitude_named Original.signature1.1 (.big x .nil)) finish_typed

theorem finish_runs (x : Int) :
    Client.run beforeFile (finish (.big x)) =
      some ([(increment (.big x), .big (x + 1))], .big (x + 1)) := by
  have answer : Request.answer beforeFile (increment (.big x)) = some (.big (x + 1)) := by
    unfold increment
    rw [Request.call_answer before_verified next_named]
    change (invoke Original.sourceText Original.declarations 0 [.big x]).bind _ = _
    rw [Original.interpret0]
    rfl
  rw [finish, Client.run, answer]
  rfl

def absolute (x : Int) := if x < 0 then -x else x

theorem magnitude_answer (x : Int) :
    Request.answer beforeFile (magnitude x) = some (.big (absolute x)) := by
  unfold magnitude
  rw [Request.call_answer before_verified magnitude_named]
  change (invoke Original.sourceText Original.declarations 2 [.big x]).bind _ = _
  rw [Original.interpret2]
  simp [Original.src2, Term.execute, Outcome.observe, Except.map, Except.toOption, absolute] <;> grind

theorem dispatch_text (s : List UInt16) (x : Int) (valid : JSText.Valid s) :
    Client.run afterFile (dispatch (.str s) x) =
      some ([(test (.str s), .bool true), (magnitude x, .big (absolute x)),
        (increment (.big (absolute x)), .big (absolute x + 1))], .big (absolute x + 1)) := by
  have correct := dispatch_typed x (.str s) valid (.inl rfl)
  have guard : Request.answer beforeFile (test (.str s)) = some (.bool true) :=
    Request.guard_answer before_verified isText_named Original.read_guard3
  rw [← (source_preserves_client correct).2, dispatch, Client.run, guard]
  simp only [Option.bind_eq_bind, Option.bind_some, Client.run, magnitude_answer, finish_runs]

theorem dispatch_bigint (n x : Int) :
    Client.run afterFile (dispatch (.big n) x) =
      some ([(test (.big n), .bool false), (increment (.big x), .big (x + 1))],
        .big (x + 1)) := by
  have correct := dispatch_typed x (.big n) trivial (.inr rfl)
  have guard : Request.answer beforeFile (test (.big n)) = some (.bool false) :=
    Request.guard_answer before_verified isText_named Original.read_guard3
  rw [← (source_preserves_client correct).2, dispatch, Client.run, guard]
  simp only [Option.bind_eq_bind, Option.bind_some, finish_runs]

end Example
#print axioms Example.dispatch_text
#print axioms Example.dispatch_bigint
