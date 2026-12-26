import EcmaEvalComplete
import EcmaIntrinsicLaws

/- The reader lowers r.method(...es) to a checked receiver preceding
   the argument expressions. This module relates that lowering to the
   small-step semantics without a fuel bound. A nullish receiver fails
   before the first argument. For every other primitive, method dispatch
   and argument conversions wait for the last argument. -/
namespace ECMA.TextMethods
open Primitive

def call (op : Intrinsic) (r : Expr) (es : List Expr) : Expr :=
  .prim op (.prim .textReceiver [r] :: es)

theorem evaluation (p : Program) (f : Eval.Handler) (ρ : Env) (op : Intrinsic)
    (r : Expr) (es : List Expr) :
    Eval.expr p f ρ (call op r es) =
      Eval.seq (Eval.expr p f ρ r) fun v =>
        if v.nullish then some (.error .typeError) else Eval.args p f ρ (.prim op) [v] es := by
  simp only [call, Eval.expr, Eval.args]
  cases Eval.expr p f ρ r with
  | none => rfl
  | some result =>
    cases result with
    | error => rfl
    | ok x => cases x <;> rfl

-- A failing argument needs no derivation at all for its suffix.
inductive Arguments (p : Program) (ρ : Env) :
    List Expr → Except Error (List Value) → Prop where
  | nil : Arguments p ρ [] (.ok [])
  | abrupt (failure : Red p (.eval ρ e []) (.error err)) :
      Arguments p ρ (e :: es) (.error err)
  | next (head : Red p (.eval ρ e []) (.ok v)) (rest : Arguments p ρ es result) :
      Arguments p ρ (e :: es) (result.map (v :: ·))

variable {p : Program} {ρ : Env} {r : Expr} {v : Value} {es : List Expr}
  {op : Intrinsic} {c : Completion}

def dispatch (op : Intrinsic) (done : List Value) :
    Except Error (List Value) → Option Completion
  | .error err => some (.error err)
  | .ok vs => native op (done.reverse ++ vs)

private theorem dispatch_next (op : Intrinsic) (done : List Value) (v : Value)
    (result : Except Error (List Value)) :
    dispatch op done (result.map (v :: ·)) = dispatch op (v :: done) result := by
  cases result <;> simp [Except.map, dispatch]

private theorem collect {fuel : Nat} {done : List Value}
    (answer : Eval.args p (Eval.eval p fuel) ρ (.prim op) done es = some c) :
    ∃ result, Arguments p ρ es result ∧ dispatch op done result = some c := by
  induction es generalizing done with
  | nil =>
    refine ⟨.ok [], .nil, ?_⟩
    simpa only [Eval.args, dispatch, List.append_nil] using answer
  | cons e es ih =>
    rw [Eval.args] at answer
    cases eq : Eval.expr p (Eval.eval p fuel) ρ e with
    | none => rw [eq] at answer; cases answer
    | some first =>
      rw [eq] at answer
      have step := Eval.expr_iff.mpr ⟨fuel, eq⟩
      cases first with
      | error err => exact ⟨.error err, .abrupt step, answer⟩
      | ok v =>
        obtain ⟨result, args, last⟩ := ih (done := v :: done) answer
        exact ⟨_, .next step args, by rw [dispatch_next]; exact last⟩

private theorem continueAt {k : Stack} {final : Completion}
    (head : Red p (.eval ρ r []) c) (tail : Red p (resume k c) final) :
    Red p (.eval ρ r k) final := by
  obtain ⟨fuel, answer⟩ := Eval.expr_iff.mp head
  exact Eval.expr_sound (Eval.eval_sound p fuel) ρ r answer tail

private theorem execute {done : List Value} {result : Except Error (List Value)}
    (args : Arguments p ρ es result) (last : dispatch op done result = some c) :
    Red p (.args ρ (.prim op) done es []) c := by
  induction args generalizing done with
  | nil =>
    rw [dispatch, List.append_nil] at last
    apply Red.step (.applyNative last)
    cases c with
    | ok => exact .done
    | error => exact .abrupt
  | abrupt failure =>
    rw [dispatch] at last
    cases last
    exact .step .nextArg (continueAt failure .abrupt)
  | next head _ ih =>
    rw [dispatch_next] at last
    exact .step .nextArg (continueAt head (.step .saveArg (ih last)))

theorem call_iff :
    Red p (.eval ρ (call op r es) []) c ↔
      (∃ err, Red p (.eval ρ r []) (.error err) ∧ c = .error err) ∨
      ∃ v, Red p (.eval ρ r []) (.ok v) ∧
        (if v.nullish then c = .error .typeError else
          ∃ result, Arguments p ρ es result ∧ dispatch op [v] result = some c) := by
  constructor
  · intro red
    obtain ⟨fuel, answer⟩ := Eval.expr_iff.mp red
    rw [evaluation] at answer
    cases eq : Eval.expr p (Eval.eval p fuel) ρ r with
    | none => rw [eq] at answer; cases answer
    | some first =>
      rw [eq] at answer
      have step := Eval.expr_iff.mpr ⟨fuel, eq⟩
      cases first with
      | error err => exact .inl ⟨err, step, (Option.some.inj answer).symm⟩
      | ok v =>
        refine .inr ⟨v, step, ?_⟩
        rw [Eval.seq] at answer
        split
        · rename_i nullish
          rw [ite_eq_left nullish] at answer
          exact (Option.some.inj answer).symm
        · rename_i live
          rw [ite_eq_right live] at answer
          exact collect answer
  · intro h
    apply Red.step .primitive
    apply Red.step .nextArg
    apply Red.step .primitive
    apply Red.step .nextArg
    rcases h with ⟨err, fail, rfl⟩ | ⟨v, head, rest⟩
    · exact continueAt fail .abrupt
    apply continueAt head
    apply Red.step .saveArg
    split at rest
    · rename_i nullish
      subst c
      have bad : native .textReceiver [v].reverse = some (.error .typeError) := by
        rcases (nullish_iff v).mp nullish with rfl | rfl <;> rfl
      exact .step (.applyNative bad) .abrupt
    · rename_i live
      have good : native .textReceiver [v].reverse = some (.ok v) := by
        cases v <;> first | rfl | contradiction
      obtain ⟨result, args, answer⟩ := rest
      exact .step (.applyNative good) (.step .saveArg (execute args answer))

theorem Arguments.unique {a b : Except Error (List Value)}
    (first : Arguments p ρ es a) (second : Arguments p ρ es b) : a = b := by
  induction first generalizing b with
  | nil => cases second; rfl
  | abrupt failure =>
    cases second with
    | abrupt other => cases failure.unique other; rfl
    | next head _ => cases failure.unique head
  | next head _ ih =>
    cases second with
    | abrupt failure => cases head.unique failure
    | next other rest =>
      cases head.unique other
      rw [ih rest]

theorem nullish_iff_error (receiver : Red p (.eval ρ r []) (.ok v)) (h : v.nullish = true) :
    Red p (.eval ρ (call op r es) []) c ↔ c = .error .typeError := by
  rw [call_iff]
  constructor
  · rintro (⟨_, fail, _⟩ | ⟨_, head, result⟩)
    · cases receiver.unique fail
    · cases receiver.unique head
      rwa [ite_eq_left h] at result
  · exact fun eq => .inr ⟨v, receiver, by rw [ite_eq_left h]; exact eq⟩

theorem dispatch_iff {result : Except Error (List Value)}
    (receiver : Red p (.eval ρ r []) (.ok v)) (live : v.nullish = false)
    (arguments : Arguments p ρ es result) :
    Red p (.eval ρ (call op r es) []) c ↔ dispatch op [v] result = some c := by
  rw [call_iff]
  constructor
  · rintro (⟨_, fail, _⟩ | ⟨_, head, rest⟩)
    · cases receiver.unique fail
    · cases receiver.unique head
      simp only [live, Bool.false_eq_true, ite_false] at rest
      obtain ⟨_, args, answer⟩ := rest
      rwa [arguments.unique args]
  · intro eq
    exact .inr ⟨v, receiver, by simp only [live, Bool.false_eq_true, ite_false]; exact ⟨_, arguments, eq⟩⟩

theorem arguments_error_iff {err : Error}
    (receiver : Red p (.eval ρ r []) (.ok v)) (live : v.nullish = false)
    (arguments : Arguments p ρ es (.error err)) :
    Red p (.eval ρ (call op r es) []) c ↔ c = .error err := by
  rw [dispatch_iff receiver live arguments, dispatch, Option.some.injEq, eq_comm]

theorem arguments_values_iff {vs : List Value}
    (receiver : Red p (.eval ρ r []) (.ok v)) (live : v.nullish = false)
    (arguments : Arguments p ρ es (.ok vs)) :
    Red p (.eval ρ (call op r es) []) c ↔ native op (v :: vs) = some c := by
  rw [dispatch_iff receiver live arguments, dispatch]
  rfl

-- An indexed Reference has a different order. Both the base expression
-- and the key must finish before GetValue can reject a nullish base.
theorem primitive_iff :
    Red p (.eval ρ (.prim op es) []) c ↔
      ∃ result, Arguments p ρ es result ∧ dispatch op [] result = some c := by
  constructor
  · intro red
    obtain ⟨fuel, answer⟩ := Eval.expr_iff.mp red
    rw [Eval.expr] at answer
    exact collect answer
  · rintro ⟨result, args, last⟩
    exact .step .primitive (execute args last)

theorem indexed_iff {key : Expr} {answer : Completion}
    (receiver : Red p (.eval ρ r []) (.ok v)) (index : Red p (.eval ρ key []) answer) :
    Red p (.eval ρ (.prim .textIndex [r, key]) []) c ↔
      (match answer with
        | .error err => some (.error err)
        | .ok i => native .textIndex [v, i]) = some c := by
  rw [primitive_iff]
  cases answer with
  | error err =>
    have args : Arguments p ρ [r, key] (.error err) := .next receiver (.abrupt index)
    constructor
    · rintro ⟨_, other, h⟩
      rw [other.unique args] at h
      exact h
    · exact fun h => ⟨_, args, h⟩
  | ok i =>
    have args : Arguments p ρ [r, key] (.ok [v, i]) :=
      .next receiver (.next index .nil)
    constructor
    · rintro ⟨_, other, h⟩
      rw [other.unique args] at h
      exact h
    · exact fun h => ⟨_, args, h⟩

-- Results of native calls, stated directly using the UTF-16 input,
-- normalized positions and occurrence predicates.
open JSText

theorem indexed_number (s : Units) (x : JSNumber) (u : UInt16) :
    native .textIndex [.str s, .num x] = some (.ok (.str [u])) ↔
      ∃ k : Nat, x.Position k ∧ s[k]? = some u := by
  rw [← Outcome.lookup_success]
  simp only [native, Intrinsic.indexed, Outcome.lookup, Outcome.run]
  by_cases h : x.inBounds s.length = true <;> simp [-JSNumber.inBounds, h]

theorem indexed_missing (s : Units) (x : JSNumber) :
    native .textIndex [.str s, .num x] = some (.ok .undef) ↔
      ¬ ∃ k : Nat, x.Position k ∧ k < s.length := by
  rw [← x.bounds_iff]
  simp only [native, Intrinsic.indexed]
  cases x.inBounds s.length <;> simp

theorem indexed_bigint (s : Units) (z : Int) (u : UInt16) :
    native .textIndex [.str s, .big z] = some (.ok (.str [u])) ↔
      0 ≤ z ∧ s[z.toNat]? = some u := by
  simp only [native, Intrinsic.indexed]
  split
  · rename_i inside
    simp [inside.1, inside.2]
  · rename_i outside
    by_cases sign : 0 ≤ z
    · have le : s.length ≤ z.toNat := Nat.le_of_not_gt (fun lt => outside ⟨sign, lt⟩)
      simp [List.getElem?_eq_none le]
    · simp [sign]

theorem charAt_iff (s : Units) (x : JSNumber) (u : UInt16) :
    native .charAt [.str s, .num x] = some (.ok (.str [u])) ↔
      ∃ k : Nat, x.offset = .integer k ∧ s[k]? = some u := by
  rw [← JSText.charAt_iff]
  change some (Except.ok (Value.str (charAt s x)) : Completion) = _ ↔ _
  simp

theorem at_iff (s : Units) (x : JSNumber) (u : UInt16) :
    native .textAt [.str s, .num x] = some (.ok (.str [u])) ↔
      ∃ i : Nat, s[i]? = some u ∧
        (x.offset = .integer i ∨ x.offset = .integer ((i : Int) - s.length)) := by
  rw [← Offset.at_iff]
  change some (Except.ok (((Offset.at? s x.offset).map fun c => Value.str [c]).getD .undef)
    : Completion) = _ ↔ _
  cases Offset.at? s x.offset <;> simp

theorem charCodeAt_nan (s : Units) (x : JSNumber) :
    native .charCodeAt [.str s, .num x] = some (.ok (.num .nan)) ↔
      ¬ ∃ k : Nat, x.offset = .integer k ∧ k < s.length := by
  rw [← JSText.charAt_empty, ← JSText.charCodeAt_nan]
  change some (Except.ok (Value.num (charCodeAt s x)) : Completion) = _ ↔ _
  simp

theorem codePointAt_iff (s : Units) (x : JSNumber) (n : Nat) :
    (∃ z, native .codePointAt [.str s, .num x] = some (.ok (.num z)) ∧
      z.toBig? = some (Int.ofNat n)) ↔
      ∃ k : Nat, x.offset = .integer k ∧
        ∃ u, s[k]? = some u ∧ pointValue u s[k+1]? = n := by
  rw [← point_iff]
  have eq : point? s x.offset = some n ↔
      (codePointAt s x).bind JSNumber.toBig? = some (Int.ofNat n) := by
    rw [codePointAt_exact]
    cases point? s x.offset <;> simp [Int.ofNat_inj]
  rw [eq]
  change (∃ z, some (Except.ok (((codePointAt s x).map Value.num).getD .undef) : Completion)
    = some (.ok (.num z)) ∧ _) ↔ _
  cases codePointAt s x <;> simp

theorem includes_iff (s needle : Units) (x : JSNumber) :
    native .includes [.str s, .str needle, .num x] = some (.ok (.bool true)) ↔
      ∃ j, Offset.absolute s.length x.offset ≤ j ∧ occursAt s needle j := by
  rw [← indexOf_exists]
  change some (Except.ok (Value.bool (indexOf s needle x.offset).isSome) : Completion) = _ ↔ _
  simp

theorem startsWith_iff (s needle : Units) (x : JSNumber) :
    native .startsWith [.str s, .str needle, .num x] = some (.ok (.bool true)) ↔
      occursAt s needle (Offset.absolute s.length x.offset) := by
  rw [← startsAt_iff]
  change some (Except.ok (Value.bool (startsAt s needle x.offset)) : Completion) = _ ↔ _
  simp

theorem endsWith_iff (s needle : Units) (x : JSNumber) :
    native .endsWith [.str s, .str needle, .num x] = some (.ok (.bool true)) ↔
      needle.length ≤ Offset.absolute s.length x.offset ∧
        occursAt s needle (Offset.absolute s.length x.offset - needle.length) := by
  rw [← endsAt_iff]
  change some (Except.ok (Value.bool (endsAt s needle x.offset)) : Completion) = _ ↔ _
  simp

theorem indexOf_iff (s needle : Units) (x result : JSNumber) :
    native .indexOf [.str s, .str needle, .num x] = some (.ok (.num result)) ↔
      SearchResult s needle x.offset result := by
  rw [← indexOf_result]
  change some (Except.ok (Value.num (Locate.indexNumber (indexOf s needle x.offset)))
    : Completion) = _ ↔ _
  simp

theorem lastIndexOf_iff (s needle : Units) (x result : JSNumber) :
    native .lastIndexOf [.str s, .str needle, .num x] = some (.ok (.num result)) ↔
      LastSearchResult s needle x.lastOffset result := by
  rw [← lastIndexOf_result]
  change some (Except.ok (Value.num (Locate.indexNumber (lastIndexOf s needle x.lastOffset)))
    : Completion) = _ ↔ _
  simp

theorem slice_index {s result : Units} {a b : JSNumber} (j : Nat)
    (h : native .slice [.str s, .num a, .num b] = some (.ok (.str result))) :
    result[j]? = if j < Offset.clamp s.length b.offset - Offset.clamp s.length a.offset then
      s[Offset.clamp s.length a.offset + j]? else none := by
  change some (Except.ok (Value.str (Offset.slice s a.offset b.offset)) : Completion) = _ at h
  cases Value.str.inj (Except.ok.inj (Option.some.inj h))
  exact Offset.slice_index ..

theorem substring_index {s result : Units} {a b : JSNumber} (j : Nat)
    (h : native .substring [.str s, .num a, .num b] = some (.ok (.str result))) :
    result[j]? = if j < result.length then
      s[min (Offset.absolute s.length a.offset) (Offset.absolute s.length b.offset) + j]?
      else none := by
  change some (Except.ok (Value.str (Offset.substring s a.offset b.offset)) : Completion) = _ at h
  cases Value.str.inj (Except.ok.inj (Option.some.inj h))
  exact Offset.substring_index ..

theorem concatenate (s : Units) (ts : List Units) (ok : Valid s) :
    native .concat (.str s :: ts.map Value.str) =
      if Valid (s ++ ts.flatten) then some (.ok (.str (s ++ ts.flatten))) else none := by
  change Intrinsic.concatenate s (ts.map Value.str) = _
  induction ts generalizing s with
  | nil => simp only [List.map_nil, List.flatten_nil, List.append_nil, ite_eq_left ok,
      Intrinsic.concatenate]
  | cons t ts ih =>
    simp only [List.map_cons, List.flatten_cons, Intrinsic.concatenate, Intrinsic.withText,
      Intrinsic.textUnits, Option.bind_some, ← List.append_assoc]
    split
    · exact ih _ (by assumption)
    · rename_i bad
      symm
      apply ite_eq_right
      simp only [Valid, List.length_append] at bad ⊢
      omega

end ECMA.TextMethods
