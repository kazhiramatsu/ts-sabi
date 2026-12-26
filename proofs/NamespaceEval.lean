import NamespaceRuntime

namespace ECMA.Namespaces
open Source

/- Resource checks guard admission only. A successful symbolic run
   simulates concrete execution without any arithmetic bound. -/
abbrev nodeLimit : Nat := 512
abbrev stepLimit : Nat := 512

def Term.nodes : Term → Nat
  | .arg _ | .literal _ => 1
  | .binary _ a b => a.nodes + b.nodes + 1

def symbolic : Arithmetic Term where
  literal := .literal
  apply op a b :=
    if a.nodes + b.nodes + 1 ≤ nodeLimit then some (.binary op a b) else none

def Env.calculate (xs : List Int) (env : Env Term) : Env Int :=
  ⟨env.scope,env.params,env.values.map (Term.value xs)⟩

def Frame.calculate (xs : List Int) : Frame Term → Frame Int
  | .left env op rhs => .left (env.calculate xs) op rhs
  | .right op x => .right op (x.value xs)
  | .args env scope fn rev pending => .args (env.calculate xs) scope fn (rev.map (Term.value xs)) pending

def Machine.calculate (xs : List Int) : Machine Term → Machine Int
  | .enter env e stack => .enter (env.calculate xs) e (stack.map (Frame.calculate xs))
  | .leave x stack => .leave (x.value xs) (stack.map (Frame.calculate xs))

theorem completed_value (xs : List Int) (s : Machine Term) :
    completed (s.calculate xs) = (completed s).map (Term.value xs) := by
  cases s with
  | enter => rfl
  | leave _ stack => cases stack <;> rfl

theorem step_value {t : Table} {s next : Machine Term} (xs : List Int)
    (move : step symbolic t s = some next) :
    step concrete t (s.calculate xs) = some (next.calculate xs) := by
  cases s with
  | enter env e stack =>
    cases e with
    | literal n | binary op a b => cases move; rfl
    | «variable» name =>
      rw [step] at move
      obtain ⟨v,got,tail⟩ := Option.bind_eq_some_iff.mp move
      cases tail
      simp [Machine.calculate,Env.calculate,step,List.getElem?_map,got]
    | call path args =>
      rw [step] at move
      obtain ⟨⟨scope,fn⟩,found,move⟩ := Option.bind_eq_some_iff.mp move
      obtain ⟨_,arity,move⟩ := Option.bind_eq_some_iff.mp move
      simp [_root_.guard,failure] at arity
      cases args <;> cases move <;>
        simp [Machine.calculate,Frame.calculate,Env.calculate,step,found,arity,_root_.guard]
  | leave v stack =>
    cases stack with
    | nil => contradiction
    | cons f stack =>
      cases f with
      | left => cases move; rfl
      | right op x =>
        rw [step] at move
        obtain ⟨res,h,eq⟩ := Option.bind_eq_some_iff.mp move
        simp [symbolic] at h
        obtain ⟨_,rfl⟩ := h
        cases eq
        rfl
      | args env scope fn rev pending =>
        cases pending <;> cases move <;>
          simp [Machine.calculate,Frame.calculate,Env.calculate,step,List.map_reverse]

theorem run_value {t : Table} {n : Nat} {s : Machine Term} {p : Term} (xs : List Int)
    (ok : run symbolic t n s = some p) :
    run concrete t n (s.calculate xs) = some (p.value xs) := by
  induction n generalizing s with
  | zero =>
    rw [run] at ok
    rw [run,completed_value,ok]
    rfl
  | succ n ih =>
    rw [run] at ok
    rw [run,completed_value]
    cases done : completed s with
    | some v => rw [done] at ok; cases ok; rfl
    | none =>
      rw [done] at ok
      obtain ⟨next,move,ok⟩ := Option.bind_eq_some_iff.mp ok
      exact Option.bind_eq_some_iff.mpr ⟨_,step_value xs move,ih ok⟩

def symbols (n : Nat) := (List.range n).map Term.arg

def compile (t : Table) (scope : Scope) (f : Function) : Option Term :=
  run symbolic t stepLimit (start scope f (symbols f.params.length))

theorem symbols_value (xs : List Int) :
    (symbols xs.length).map (Term.value xs) = xs := by
  apply List.ext_getElem
  · simp [symbols]
  · intro i _ hi
    simp [symbols,Term.value,argument,hi]

theorem compile_returns {t : Table} {scope : Scope} {f : Function} {p : Term}
    (ok : compile t scope f = some p) (xs : List Int) (arity : xs.length = f.params.length) :
    Returns t scope f xs (p.value xs) := by
  refine ⟨stepLimit,?_⟩
  unfold compile at ok
  have h := run_value xs ok
  simpa only [start,Machine.calculate,Env.calculate,← arity,symbols_value,List.map_nil] using h

end ECMA.Namespaces
