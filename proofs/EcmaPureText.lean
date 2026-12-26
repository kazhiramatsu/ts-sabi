import EcmaPurity
import EcmaStringLaws
import EcmaValidity

/- An additional host policy for typed calls. ECMA-262 (2025) §10.4.3.4
   StringCreate installs length as a non-configurable own data property.
   StringGetOwnProperty (§10.4.3.5) also provides own data at integral
   positions strictly within the UTF-16 sequence. Delay each check until
   evaluation of the receiver and key is complete. Out-of-bounds reads
   may invoke an inherited getter. The guarantee concerns typed calls. -/
namespace ECMA.Purity.Text
open Primitive

def permitted (op : Intrinsic) (es : List Expr) : Bool :=
  if op == .length then es.length == 1
  else if op == .textIndex then es.length == 2
  else localOp op

-- Enforce the syntactic restriction on every path through every procedure,
-- including unreachable code. A second check covers executed receivers.
mutual
  def check : Expr → Bool
    | .lit _ | .var _ => true
    | .una _ a => check a
    | .bin _ a b | .bind _ a b => check a && check b
    | .cond c a b => check c && check a && check b
    | .call _ args => arguments args
    | .prim op args => permitted op args && arguments args

  def arguments : List Expr → Bool
    | [] => true
    | a :: as => check a && arguments as
end

def Approved (p : Program) : Prop := ∀ f ∈ p, check f.body = true
instance (p : Program) : Decidable (Approved p) := by unfold Approved; infer_instance

-- While computing the receiver and key, nested accesses remain checked.
-- At dispatch the machine stores evaluated arguments in reverse order.
def dispatch (target : CallTarget) (done : List Value) (rest : List Expr) : Bool :=
  match target with
  | .direct f => f.isSome
  | .prim .length =>
    match done, rest with
    | [], [_] | [.str _], [] => true
    | _, _ => false
  | .prim .textIndex =>
    match done, rest with
    | [], [_,_] | [_], [_] => true
    | [.num n,.str units], [] => n.inBounds units.length
    | [.big z,.str units], [] => decide (0 ≤ z ∧ z.toNat < units.length)
    | _, _ => false
  | .prim op => localOp op

def external (p : Program) : State → Bool
  | .eval _ (.prim op args) _ => !permitted op args
  | .args _ target done rest _ => !dispatch target done rest
  | s => Purity.external p s

variable {p : Program} {s t : State} {c : Completion} {f : Proc} {vs : List Value}

theorem length_iff (p : Program) (ρ : Env) (done : List Value) (k : Stack) :
    external p (.args ρ (.prim .length) done [] k) = false ↔
      ∃ units, done = [.str units] := by
  cases done with
  | nil => simp [external,dispatch]
  | cons v rest => cases v <;> cases rest <;> simp [external,dispatch]

-- Number::toString (§6.1.6.1.20) maps both numeric zeros to "0".
-- Literal string keys (including "-0") are outside this policy.
def Index (key : Value) (i : Nat) : Prop :=
  match key with
  | .num n => n.Position i
  | .big z => 0 ≤ z ∧ z.toNat = i
  | _ => False

theorem index_iff (p : Program) (ρ : Env) (done : List Value) (k : Stack) :
    external p (.args ρ (.prim .textIndex) done [] k) = false ↔
      ∃ key units i, done = [key,.str units] ∧ Index key i ∧ i < units.length := by
  match done with
  | [] | [_] | _ :: _ :: _ :: _ => simp [external,dispatch]
  | [key,value] =>
    cases value <;> cases key <;>
      simp [external,dispatch,Index,and_assoc,-JSNumber.inBounds,JSNumber.bounds_iff]

theorem index_native {key : Value} {units : JSText.Units} {i : Nat}
    (atKey : Index key i) (lt : i < units.length) :
    native .textIndex [.str units,key] = some (.ok (.str [units[i]])) := by
  cases key <;> simp only [Index] at atKey <;> try contradiction
  case num => exact (TextMethods.indexed_number _ _ _).mpr ⟨i,atKey,List.getElem?_eq_getElem lt⟩
  case big =>
    obtain ⟨nonneg,rfl⟩ := atKey
    exact (TextMethods.indexed_bigint _ _ _).mpr ⟨nonneg,List.getElem?_eq_getElem lt⟩

theorem internal_of_strict (ok : Purity.external p s = false) : external p s = false := by
  cases s with
  | eval ρ e k =>
    cases e <;> try exact ok
    rename_i op args
    cases op <;> first | rfl | contradiction
  | args ρ target done rest k =>
    cases target with
    | direct callee => cases callee <;> first | rfl | contradiction
    | prim op => cases op <;> first | rfl | contradiction
  | ret | thrown => rfl

-- A successful derivation carries evidence at every machine transition.
inductive CleanRun (p : Program) : State → Completion → Prop where
  | done : CleanRun p (.ret v []) (.ok v)
  | abrupt : CleanRun p (.thrown err) (.error err)
  | step {s t : State} {c : Completion} (internal : external p s = false) (head : Step p s t) (tail : CleanRun p t c) :
      CleanRun p s c

theorem CleanRun.forget (trace : CleanRun p s c) : Red p s c := by
  induction trace with
  | done => exact .done
  | abrupt => exact .abrupt
  | step _ head _ ih => exact .step head ih

theorem CleanRun.tail (trace : CleanRun p s c) (head : Step p s t) : CleanRun p t c := by
  cases trace with
  | done | abrupt => cases head
  | step _ actual rest => exact head.unique actual ▸ rest

theorem CleanRun.step_iff (head : Step p s t) (safe : external p s = false) :
    CleanRun p s c ↔ CleanRun p t c :=
  ⟨(·.tail head),.step safe head⟩

theorem CleanRun.visited (trace : CleanRun p (start f vs) c)
    (path : Scope.Visited p f vs s) : CleanRun p s c := by
  rcases path with rfl | later
  · exact trace
  induction later with
  | single head => exact trace.tail head
  | tail _ head ih => exact ih.tail head

theorem CleanRun.no_access (trace : CleanRun p (start f vs) c)
    (path : Scope.Visited p f vs s) : external p s = false := by
  cases trace.visited path with
  | done | abrupt => rfl
  | step internal _ _ => exact internal

theorem CleanRun.receiver {done : List Value} (trace : CleanRun p (start f vs) c)
    (path : Scope.Visited p f vs (.args ρ (.prim .length) done [] k)) :
    ∃ units, done = [.str units] :=
  (length_iff _ _ _ _).mp (trace.no_access path)

theorem CleanRun.indexed {done : List Value} (trace : CleanRun p (start f vs) c)
    (path : Scope.Visited p f vs (.args ρ (.prim .textIndex) done [] k)) :
    ∃ key units i, done = [key,.str units] ∧ Index key i ∧ i < units.length :=
  (index_iff _ _ _ _).mp (trace.no_access path)

-- Valid inputs and literals bound every reached key by the ECMAScript
-- string limit even when the argument was an arbitrary precision bigint.
theorem CleanRun.indexed_valid {done : List Value} (trace : CleanRun p (start f vs) c)
    (path : Scope.Visited p f vs (.args ρ (.prim .textIndex) done [] k))
    (ok : LiteralsValid p) (member : f ∈ p) (inputs : ∀ x ∈ vs, x.Valid) :
    ∃ key units i, done = [key,.str units] ∧ Index key i ∧ i < units.length ∧
      i < JSText.limit ∧ ∃ u, units[i]? = some u ∧
        native .textIndex done.reverse = some (.ok (.str [u])) := by
  have safe : ∀ s, Scope.Visited p f vs s → Validity.state s := by
    intro s visited
    have initial := Validity.initial ok member inputs
    rcases visited with rfl | steps
    · exact initial
    induction steps with
    | single step => exact Validity.preserves ok step initial
    | tail _ step ih => exact Validity.preserves ok step ih
  have doneValid := (safe _ path).2.2.1
  obtain ⟨key,units,i,rfl,pos,lt⟩ := trace.indexed path
  have valid : JSText.Valid units := doneValid (.str units) (by simp)
  exact ⟨key,units,i,rfl,pos,lt,Nat.lt_trans lt valid,units[i],
    List.getElem?_eq_getElem lt,index_native pos lt⟩

-- A clean index dispatch is possible exactly when a real code unit
-- exists and returning that unit leaves a clean continuation. An ordinary
-- interpreter result of undefined cannot witness an out-of-bounds read.
theorem CleanRun.index_dispatch_iff {done : List Value} :
    CleanRun p (.args ρ (.prim .textIndex) done [] k) c ↔
      ∃ key units i u, done = [key,.str units] ∧ Index key i ∧ units[i]? = some u ∧
        CleanRun p (.ret (.str [u]) k) c := by
  constructor
  · intro trace
    have safe : external p (.args ρ (.prim .textIndex) done [] k) = false := by
      cases trace with
      | step internal _ _ => exact internal
    obtain ⟨key,units,i,rfl,pos,lt⟩ := (index_iff _ _ _ _).mp safe
    refine ⟨key,units,i,units[i],rfl,pos,List.getElem?_eq_getElem lt,?_⟩
    exact trace.tail (.applyNative (c := .ok (.str [units[i]])) (index_native pos lt))
  · rintro ⟨key,units,i,u,rfl,pos,hit,tail⟩
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    exact .step ((index_iff _ _ _ _).mpr ⟨key,units,i,rfl,pos,lt⟩)
      (.applyNative (c := .ok (.str [units[i]])) (index_native pos lt)) tail

theorem CleanRun.index_literals_iff {receiver key : Value} :
    CleanRun p (.eval ρ (.prim .textIndex [.lit receiver,.lit key]) k) c ↔
      ∃ units i u, receiver = .str units ∧ Index key i ∧ units[i]? = some u ∧
        CleanRun p (.ret (.str [u]) k) c := by
  rw [step_iff .primitive rfl,step_iff .nextArg rfl,step_iff .literal rfl,
    step_iff .saveArg rfl,step_iff .nextArg rfl,step_iff .literal rfl,
    step_iff .saveArg rfl,index_dispatch_iff]
  simp [and_assoc]

-- Keep the same arbitrary host interface and rejection trace. A checked
-- string length or in-bounds index cannot invoke the host.
def execute {σ : Type} (p : Program) (host : Host σ) :
    Nat → State → σ → Result × σ × List State
  | 0, s, w => (run p 0 s, w, [])
  | n + 1, s, w =>
    match final s with
    | some c => (.done c, w, [])
    | none =>
      if external p s then
        match host s w with
        | (none, w') => (.unsupported, w', [s])
        | (some t, w') =>
          let (result, after, trace) := execute p host n t w'
          (result, after, s :: trace)
      else
        match tick p s with
        | none => (.unsupported, w, [])
        | some t => execute p host n t w

theorem CleanRun.unchanged (trace : CleanRun p s c) {σ : Type} (host : Host σ)
    (w : σ) (fuel : Nat) : execute p host fuel s w = (run p fuel s,w,[]) := by
  induction trace generalizing fuel with
  | done | abrupt => cases fuel <;> rfl
  | step internal head _ ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [execute,run,head.incomplete,internal,Bool.false_eq_true,ite_false,head.tick_eq]
      exact ih fuel

end ECMA.Purity.Text
