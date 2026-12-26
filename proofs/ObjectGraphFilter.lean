import ObjectGraphFold

/- ECMA-262 (2025) §23.1.3.8. Pure arrow predicates on dense ordinary
   arrays. Strict reference equality tests identity. Bigint order tests
   are accepted when the two affine forms have the same slope, ensuring
   that the selected indices are valid at every input. -/
namespace ECMA.Objects.Graph
open Script (Linear number)
open Collections (Row)

namespace ArrayOps

inductive Comparison where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

def Comparison.numbers (a b : Int) : Comparison → Bool
  | .eq => a == b
  | .ne => a != b
  | .lt => a < b
  | .le => a ≤ b
  | .gt => a > b
  | .ge => a ≥ b

def Comparison.identity (same : Bool) : Comparison → Option Bool
  | .eq => some same
  | .ne => some (!same)
  | _ => none

def Comparison.check (op : Comparison) : Point Linear → Point Linear → Option Bool
  | .value a, .value b =>
    if a.slope = b.slope then some (op.numbers a.base b.base) else none
  | .ref a, .ref b => op.identity (a == b)
  | _, _ => op.identity false

def Comparison.eval (op : Comparison) : Val → Val → Option Bool
  | .prim (.big a), .prim (.big b) => some (op.numbers a b)
  | .ref a, .ref b => op.identity (a == b)
  | .prim (.big _), .ref _ | .ref _, .prim (.big _) => op.identity false
  | _, _ => none

theorem Comparison.shift (op : Comparison) (a b z : Int) :
    op.numbers (a + z) (b + z) = op.numbers a b := by
  apply Bool.eq_iff_iff.mpr
  cases op <;> simp [numbers, bne] <;> omega

theorem Comparison.exact {a b : Point Linear} {op : Comparison} {keep : Bool}
    (ok : op.check a b = some keep) (x : Int) :
    op.eval (a.eval (number x)) (b.eval (number x)) = some keep := by
  cases a with
  | ref => cases b <;> exact ok
  | value a =>
    cases b with
    | ref => exact ok
    | value b =>
      simp only [check] at ok
      split at ok
      · rename_i same
        simpa only [Point.eval, Val.big, eval, number, same, Comparison.shift] using ok
      · contradiction

structure Predicate where
  slot : Nat
  left : Term
  relation : Comparison
  right : Term
  deriving DecidableEq, Repr

def Predicate.test (s : Store) (env : Symbols) (element : Point Linear) (p : Predicate) :
    Option Bool := do
  let scope := bindVar env p.slot element
  p.relation.check (← p.left.reduce s scope) (← p.right.reduce s scope)

def Predicate.call (x : Int) (vars : Vars Val) (element : Val) (p : Predicate) : Action Bool := do
  let scope := bindVar vars p.slot element
  let a ← p.left.eval x scope
  let b ← p.right.eval x scope
  let some keep := p.relation.eval a b | unsupported
  ret keep

variable {s : Store} {env : Symbols} {src dst : Ref} {n : Nat} {p : Predicate}
    {indices : List Nat} {rows : Fields Linear} {d : Delta}

theorem Predicate.call_at {v : Point Linear} {keep : Bool}
    (ok : p.test s env v = some keep) (x : Int) :
    p.call x (concrete x env) (v.eval (number x)) (heap s x) =
      some ⟨heap s x, .ok keep, []⟩ := by
  obtain ⟨a, first, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b, last, result⟩ := Option.bind_eq_some_iff.mp more
  simp only [call, ← concrete_bind]
  apply bind_ok (ys := []) (Term.at_input first x)
  apply bind_ok (ys := []) (Term.at_input last x)
  rw [Comparison.exact result x]
  rfl

def Predicate.selected (s : Store) (env : Symbols) (src : Ref) (p : Predicate) :
    List Nat → Option (Fields Linear)
  | [] => some []
  | i :: rest => do
    let value ← read s src i
    let keep ← p.test s env value
    let tail ← p.selected s env src rest
    return if keep then (.index i, value) :: tail else tail

def Predicate.visit (x : Int) (vars : Vars Val) (src : Ref) (p : Predicate) :
    List Nat → Action (List Row)
  | [] => ret []
  | i :: rest => do
    let value ← get src (.index i)
    let keep ← p.call x vars value
    let tail ← p.visit x vars src rest
    ret (if keep then (.index i, value) :: tail else tail)

theorem Predicate.visit_at (ok : p.selected s env src indices = some rows) (x : Int) :
    p.visit x (concrete x env) src indices (heap s x) =
      some ⟨heap s x, .ok (materialize x rows), []⟩ := by
  induction indices generalizing rows with
  | nil => cases ok; rfl
  | cons i rest ih =>
    obtain ⟨v, got, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨keep, test, later⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨tail, last, eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    apply bind_ok (ys := []) (get_value x got)
    apply bind_ok (ys := []) (Predicate.call_at test x)
    apply bind_ok (ys := []) (ih last)
    cases keep <;> rfl

-- Source indices in this result are still the original keys. Thus
-- duplicate references in distinct positions are accounted for.
theorem Predicate.stable (ok : p.selected s env src indices = some rows) :
    ∃ all, elements s src indices = some all ∧ rows.Sublist all ∧
      ∀ item, item ∈ rows ↔ item ∈ all ∧ p.test s env item.2 = some true := by
  induction indices generalizing rows with
  | nil => cases ok; exact ⟨[], rfl, List.Sublist.slnil, by simp⟩
  | cons i rest ih =>
    obtain ⟨v, got, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨keep, test, later⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨tail, last, eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    obtain ⟨items, readAll, sub, selected⟩ := ih last
    refine ⟨(.index i, v) :: items, ?_, ?_, ?_⟩
    · unfold read at got
      simp [elements, got, readAll]
    · cases keep
      · exact sub.cons _
      · exact sub.cons_cons _
    · intro item
      by_cases same : item = (Key.index i, v)
      · subst item; cases keep <;> simp [selected, test]
      · cases keep <;> simp [same, selected]

def Predicate.filter (s : Store) (env : Symbols) (src dst : Ref) (n : Nat) (p : Predicate) :
    Option Delta := do
  let raw ← p.selected s env src (List.range n)
  if src ≠ dst ∧ (s src).size = some n ∧ (s src).fields.lookup Dense.lengthKey = none ∧
      (s src).proto = some 1 ∧ (s src).fields.map Prod.fst = (List.range n).map Key.index ∧
      raw.length < 4294967296 ∧ s dst = (reserve raw.length).linear ∧
      (s dst).fields.map Prod.fst = (reindex raw).map Prod.fst then
    populate dst s (reindex raw)
  else none

def Predicate.exec (x : Int) (vars : Vars Val) (src dst : Ref) (n : Nat) (p : Predicate) :
    Action Val := do
  confirmLength src n
  let raw ← p.visit x vars src (List.range n)
  fill dst (reindex raw)
  ret (.ref dst)

theorem Predicate.exact (ok : p.filter s env src dst n = some d) :
    Layout s d.store ∧ ∀ x, p.exec x (concrete x env) src dst n (heap s x) =
      some (d.out x (.ref dst)) := by
  obtain ⟨raw, got, init⟩ := Option.bind_eq_some_iff.mp ok
  split at init
  · rename_i valid
    obtain ⟨layout, ran⟩ := fill_exact init
    refine ⟨layout, fun x => ?_⟩
    apply bind_ok (ys := d.events x) (length_at valid.2.1 valid.2.2.1 x)
    apply bind_ok (ys := d.events x) (Predicate.visit_at got x)
    rw [← materialize_reindex]
    have finish := bind_ok (next := fun _ => ret (Val.ref dst)) (r := .ok (.ref dst))
      (ys := []) (u := heap d.store x) (ran x) rfl
    simp only [List.append_nil] at finish
    exact finish
  · contradiction

theorem Predicate.fresh (ok : p.filter s env src dst n = some d) :
    src ≠ dst ∧ (∀ r, r ≠ dst → d.store r = s r) ∧
    ∃ raw, p.selected s env src (List.range n) = some raw ∧
      (d.store dst).size = some raw.length ∧ (d.store dst).fields = reindex raw := by
  obtain ⟨raw, got, init⟩ := Option.bind_eq_some_iff.mp ok
  split at init
  · rename_i checks
    obtain ⟨fresh, _, _, _, _, _, target, shape⟩ := checks
    refine ⟨fresh, fun _ away => initialized_elsewhere init away, raw, got, ?_,
      initialized_fields init (rebase_unique 0 raw) shape⟩
    rw [((fill_exact init).1 dst).1, target]
    simp [reserve, Cell.linear, Graph.array]
  · contradiction

theorem Predicate.output (ok : p.filter s env src dst n = some d) :
    ∃ original selected : Fields Linear, elements s src (List.range n) = some original ∧
      selected.Sublist original ∧ selected.length ≤ n ∧
      (d.store dst).size = some selected.length ∧
      (∀ item, item ∈ selected ↔ item ∈ original ∧ p.test s env item.2 = some true) ∧
      ∀ (i : Nat) (k : Key) (v : Point Linear), selected[i]? = some (k,v) →
        (d.store dst).fields[i]? = some (Key.index i,v) := by
  obtain ⟨_, _, chosen, got, size, entries⟩ := Predicate.fresh ok
  obtain ⟨original, read, sub, iff⟩ := Predicate.stable got
  refine ⟨original, chosen, read, sub, ?_, size, iff, ?_⟩
  · simpa [elements_length read] using sub.length_le
  · intro i k v hit
    rw [entries]
    exact reindex_at hit

end ArrayOps

end ECMA.Objects.Graph
