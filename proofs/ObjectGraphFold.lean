import ObjectGraphEach

/- ECMA-262 (2025) §§23.1.3.24 and 25. Dense ordinary arrays with
   expression-bodied binary arrows. The initial argument is evaluated
   before the method reads length. In its absence the first present
   element in traversal order becomes the initial accumulator. -/
namespace ECMA.Objects.Graph
open Script (Linear number)

namespace ArrayOps

structure Fold where
  right : Bool
  slot : Nat
  body : Term
  initial : Option Term
  deriving DecidableEq, Repr

def Fold.order (n : Nat) (op : Fold) :=
  if op.right then (List.range n).reverse else List.range n

def Fold.locals (vars : Vars α) (acc current : α) (op : Fold) :=
  bindVar (bindVar vars op.slot acc) (op.slot+1) current

def Fold.accumulate (s : Store) (env : Symbols) (src : Ref) (op : Fold) :
    Point Linear → List Nat → Option (Point Linear)
  | acc, [] => some acc
  | acc, i :: tail => do
    let v ← read s src i
    let result ← op.body.reduce s (op.locals env acc v)
    op.accumulate s env src result tail

def Fold.visit (x : Int) (vars : Vars Val) (src : Ref) (op : Fold) :
    Val → List Nat → Action Val
  | acc, [] => ret acc
  | acc, i :: tail => do
    let v ← get src (.index i)
    let result ← op.body.eval x (op.locals vars acc v)
    op.visit x vars src result tail

variable {s : Store} {env : Symbols} {src : Ref} {n : Nat} {op : Fold}
    {indices : List Nat} {acc out : Point Linear}

theorem Fold.visit_at (ok : op.accumulate s env src acc indices = some out) (x : Int) :
    op.visit x (concrete x env) src (acc.eval (number x)) indices (heap s x) =
      some ⟨heap s x, .ok (out.eval (number x)), []⟩ := by
  induction indices generalizing acc with
  | nil => cases ok; rfl
  | cons i tail ih =>
    obtain ⟨v, got, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a, step, last⟩ := Option.bind_eq_some_iff.mp more
    have called := Term.at_input step x
    simp only [Fold.locals, concrete_bind] at called
    exact bind_ok (ys := []) (get_value x got) (bind_ok (ys := []) called (ih last))

def Fold.reduce (s : Store) (env : Symbols) (src : Ref) (n : Nat) (op : Fold) :
    Option (Point Linear) := do
  if (s src).size = some n ∧ (s src).fields.lookup Dense.lengthKey = none ∧
      (s src).proto = some 1 ∧ (s src).fields.map Prod.fst = (List.range n).map Key.index then
    match op.initial with
    | some seed => op.accumulate s env src (← seed.reduce s env) (op.order n)
    | none =>
      let i :: tail := op.order n | none
      op.accumulate s env src (← read s src i) tail
  else none

def Fold.exec (x : Int) (vars : Vars Val) (src : Ref) (n : Nat) (op : Fold) :
    Action Val := do
  match op.initial with
  | some seed =>
    let initial ← seed.eval x vars
    confirmLength src n
    op.visit x vars src initial (op.order n)
  | none =>
    confirmLength src n
    let i :: tail := op.order n | typeError
    let initial ← get src (.index i)
    op.visit x vars src initial tail

theorem Fold.exact (ok : op.reduce s env src n = some out) (x : Int) :
    op.exec x (concrete x env) src n (heap s x) =
      some ⟨heap s x, .ok (out.eval (number x)), []⟩ := by
  unfold Fold.reduce at ok
  split at ok
  · rename_i valid
    have checked := length_at valid.1 valid.2.1 x
    unfold Fold.exec
    cases h : op.initial with
    | some seed =>
      rw [h] at ok
      obtain ⟨v, got, rest⟩ := Option.bind_eq_some_iff.mp ok
      exact bind_ok (ys := []) (Term.at_input got x)
        (bind_ok (ys := []) checked (Fold.visit_at rest x))
    | none =>
      rw [h] at ok
      apply bind_ok (ys := []) checked
      cases order : op.order n with
      | nil => simp [order] at ok
      | cons i tail =>
        simp only [order] at ok
        obtain ⟨v, got, rest⟩ := Option.bind_eq_some_iff.mp ok
        exact bind_ok (ys := []) (get_value x got) (Fold.visit_at rest x)
  · contradiction

theorem Fold.unseeded_empty (noSeed : op.initial = none)
    (size : (s src).size = some 0) (hidden : (s src).fields.lookup Dense.lengthKey = none)
    (x : Int) (vars : Vars Val) :
    op.exec x vars src 0 (heap s x) = some ⟨heap s x, .error (.error .typeError), []⟩ := by
  rw [exec, noSeed]
  apply bind_ok (ys := []) (length_at size hidden x)
  simp [order, typeError, abrupt]

theorem Fold.seeded_empty {seed : Term} (initial : op.initial = some seed)
    (size : (s src).size = some 0) (hidden : (s src).fields.lookup Dense.lengthKey = none)
    (ready : seed.reduce s env = some acc) (x : Int) :
    op.exec x (concrete x env) src 0 (heap s x) =
      some ⟨heap s x, .ok (acc.eval (number x)), []⟩ := by
  rw [exec, initial]
  apply bind_ok (ys := []) (Term.at_input ready x)
  apply bind_ok (ys := []) (length_at size hidden x)
  simp [order, visit, ret]

theorem Fold.singleton (noSeed : op.initial = none)
    (size : (s src).size = some 1) (hidden : (s src).fields.lookup Dense.lengthKey = none)
    (head : read s src 0 = some acc) (x : Int) (vars : Vars Val) :
    op.exec x vars src 1 (heap s x) =
      some ⟨heap s x, .ok (acc.eval (number x)), []⟩ := by
  rw [exec, noSeed]
  apply bind_ok (ys := []) (length_at size hidden x)
  have order : op.order 1 = [0] := by cases h : op.right <;> simp [Fold.order, h]
  rw [order]
  exact bind_ok (ys := []) (get_value x head) rfl

theorem Fold.first_left (left : op.right = false) (n : Nat) :
    op.order (n+1) = 0 :: (List.range n).map Nat.succ := by
  simp only [order, left, Bool.false_eq_true, ↓reduceIte, List.range_succ_eq_map]

theorem Fold.first_right (right : op.right = true) (n : Nat) :
    op.order (n+1) = n :: (List.range n).reverse := by
  simp [order, right, List.range_succ]

theorem Fold.append (env : Symbols) (s : Store) (src : Ref) (op : Fold)
    (acc : Point Linear) (left right : List Nat) :
    op.accumulate s env src acc (left ++ right) =
      (op.accumulate s env src acc left >>= fun a => op.accumulate s env src a right) := by
  induction left generalizing acc with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.cons_append, accumulate, ih, bind_assoc]

def Fold.step (s : Store) (env : Symbols) (op : Fold) (a : Point Linear)
    (pair : Key × Point Linear) := op.body.reduce s (op.locals env a pair.2)

-- Equivalent to a left fold over values in traversal order. The same
-- lexical environment is captured for every callback.
theorem Fold.by_values {rows : Fields Linear}
    (got : elements s src indices = some rows) (acc : Point Linear) (env : Symbols) (op : Fold) :
    op.accumulate s env src acc indices = rows.foldlM (op.step s env) acc := by
  induction indices generalizing rows acc with
  | nil => cases got; rfl
  | cons i tail ih =>
    obtain ⟨v, read, more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨rest, later, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    simp only [accumulate, ArrayOps.read, read, List.foldlM_cons, ih later, step]
    rfl

def Fold.bind (s : Store) (env : Symbols) (src : Ref) (n id : Nat) (op : Fold) : Option Frame := do
  let value ← op.reduce s env src n
  return ⟨.keep s, bindVar env id value⟩

def Fold.assign (x : Int) (vars : Vars Val) (src : Ref) (n id : Nat) (op : Fold) :
    Action (Vars Val) := do
  let value ← op.exec x vars src n
  ret (bindVar vars id value)

theorem Fold.bind_exact {id : Nat} {d : Frame}
    (ok : op.bind s env src n id = some d) :
    Layout s d.delta.store ∧ ∀ x, op.assign x (concrete x env) src n id (heap s x) =
      some (d.out x) := by
  obtain ⟨value, ran, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  refine ⟨Layout.refl _, fun x => ?_⟩
  simp only [Frame.out, concrete_bind]
  exact bind_ok (ys := []) (Fold.exact ran x) rfl

theorem Fold.frame {id : Nat} {d : Frame}
    (ok : op.bind s env src n id = some d) :
    d.delta = Delta.keep s ∧ (∀ j, j ≠ id → d.vars j = env j) ∧
      ∃ value, op.reduce s env src n = some value ∧ d.vars id = some value := by
  obtain ⟨value, ran, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨rfl, fun _ ne => by simp [bindVar, ne], value, ran, by simp [bindVar]⟩

end ArrayOps

end ECMA.Objects.Graph
