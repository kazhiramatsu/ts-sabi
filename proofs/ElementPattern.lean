import TypeApplication

/- A conditional with a single inferred variable. The binder is visible
   only in the true arm. Resolve the input before selecting either arm. -/
namespace Source

structure ElementPattern where
  input : List Nat
  fallback : List Nat

namespace ElementPattern

private def target : List Item → Option (List Nat × List Item)
  | .word op :: .group 40 [.word kw,.word v] :: .group 91 [] :: ts => do
    guard (op == letters "readonly" && kw == letters "infer")
    return (v,ts)
  | .word ty :: .punct 60 :: .word kw :: .word v :: .punct 62 :: ts => do
    guard (ty == letters "ReadonlyArray" && kw == letters "infer")
    return (v,ts)
  | _ => none

def parse : List Item → Option ElementPattern
  | .word input :: .word op :: ts => do
    guard (op == letters "extends")
    let (binder,[.punct 63, .word yes, .punct 58, .word no]) ← target ts | none
    guard (yes == binder)
    guard (no == input || ["never","string","number","bigint","boolean"].any (fun n => no == letters n))
    return ⟨input,no⟩
  | _ => none

def application : List Item → Option (List Nat × List Item)
  | [.word name,.punct 60,.word arg,.punct 62] => some (name,[.word arg])
  | [.word name,.punct 60,.word op,.word arg,.group 91 [],.punct 62] => do
    guard (op == letters "readonly")
    return (name,[.word op,.word arg,.group 91 []])
  | _ => none

def generic (d : TypeDefinition) : Option ElementPattern := do
  let pat ← parse d.terms
  guard (d.params == [pat.input])
  return pat

theorem generic_scope {d : TypeDefinition} {p : ElementPattern} (ok : generic d = some p) :
    d.params = [p.input] ∧ parse d.terms = some p := by
  unfold generic at ok
  obtain ⟨q,h,ok⟩ := Option.bind_eq_some_iff.mp ok
  by_cases eq : d.params = [q.input]
  · simp [guard,eq] at ok
    subst p
    exact ⟨eq,h⟩
  · simp [guard,eq] at ok
    cases ok

end ElementPattern
end Source
