import EcmaArrayTyped

/- An executable, pure read language for a readonly bigint array with
   one optional number parameter. Both evaluation paths preserve the
   lazy conditional. The dynamic path uses strict ECMAScript comparisons
   on binary64 values. The typed path retains explicit bounds faults. -/
namespace ECMA.Arrays
open Primitive

inductive Key where
  | first | last | argument
  deriving DecidableEq

inductive Test where
  | empty | nonempty | inside
  deriving DecidableEq

inductive Query where
  | length | absent
  | index (key : Key)
  | relative (key : Key)
  | branch (test : Test) (yes no : Query)
  deriving DecidableEq

def Key.position (n : Nat) (i : JSNumber) : Key → JSNumber
  | .first => .fromBig 0
  | .last => (JSNumber.fromBig n).sub (.fromBig 1)
  | .argument => i

def Key.offset (i : JSNumber) : Key → JSNumber
  | .first => .fromBig 0
  | .last => .fromBig (-1)
  | .argument => i

def Test.eval (xs : Dense) (i : JSNumber) : Test → Bool
  | .empty => (size xs).eq (.fromBig 0)
  | .nonempty => (JSNumber.fromBig 0).lt (size xs)
  | .inside => i.isInteger && (JSNumber.ord 0).le i && i.lt (size xs)

def Query.eval (xs : Dense) (i : JSNumber) : Query → Value
  | .length => run xs .length
  | .absent => .undef
  | .index k => run xs (.index (k.position xs.length i))
  | .relative k => run xs (.atIndex (k.offset i))
  | .branch t yes no => if t.eval xs i then yes.eval xs i else no.eval xs i

def Test.typed (n : Nat) (i : JSNumber) : Test → Bool
  | .empty => decide (n = 0)
  | .nonempty => decide (0 < n)
  | .inside => i.inBounds n

def Key.subscript (xs : List Int) (i : JSNumber) : Key → Term Int
  | .first => Term.atIndex (Term.ret xs) 0
  | .last => Term.fromEnd (Term.ret xs) 1
  | .argument => Term.byNumber (Term.ret xs) (Term.ret i)

def Query.term (xs : List Int) (i : JSNumber) : Query → Term Value
  | .length => Term.unary (Term.ret xs) fun vs => .num (.fromBig vs.length)
  | .absent => Term.ret .undef
  | .index k => Term.unary (k.subscript xs i) .big
  | .relative k => Term.unary
      (Term.binary (Term.ret xs) (Term.ret (k.offset i)) fun vs x => Offset.at? vs x.offset)
      (fun hit => match hit with | some v => .big v | none => .undef)
  | .branch t yes no =>
    Term.branch (Term.ret (t.typed xs.length i)) (yes.term xs i) (no.term xs i)

-- Within each of these regions the only observable results are the
-- size, undefined, the two endpoints and the chosen relative element.
inductive Region where
  | empty | hit | miss
  deriving DecidableEq

def classify (n : Nat) (i : JSNumber) : Region :=
  if n = 0 then .empty else if i.inBounds n then .hit else .miss

def Test.holds (r : Region) : Test → Bool
  | .empty => r == .empty
  | .nonempty => r != .empty
  | .inside => r == .hit

inductive Selection where
  | unsafeIndex | absent | length | item (key : Key)
  deriving DecidableEq

def Query.select (r : Region) : Query → Selection
  | .length => .length
  | .absent => .absent
  | .index k =>
    if r == .empty || (k == .argument && r == .miss) then .unsafeIndex else .item k
  | .relative k => if r == .empty then .absent else .item k
  | .branch t yes no => if t.holds r then yes.select r else no.select r

def Selection.value (xs : List Int) (i : JSNumber) : Selection → Value
  | .unsafeIndex | .absent => .undef
  | .length => .num (.fromBig xs.length)
  | .item k => ((Offset.at? xs (k.offset i).offset).map Value.big).getD .undef

def Selection.check (xs : List Int) (i : JSNumber) (s : Selection) : Except Fault Value :=
  if s = .unsafeIndex then .error .bounds else .ok (s.value xs i)

theorem Test.agrees (t : Test) (xs : Dense) (limit : xs.length < NativeArray.limit)
    (i : JSNumber) : t.eval xs i = t.typed xs.length i := by
  have room : xs.length ≤ 2 ^ 53 := by unfold NativeArray.limit at limit; omega
  cases t with
  | empty => exact (Source.Scalar.Binary.length_length xs.length 0 room (by decide) .eq).symm
  | nonempty => exact (Source.Scalar.Binary.length_length 0 xs.length (by decide) room .lt).symm
  | inside => rw [eval, size, ← JSNumber.before_length i xs.length room]; rfl

theorem Test.classified (t : Test) (n : Nat) (i : JSNumber) :
    t.typed n i = t.holds (classify n i) := by
  by_cases zero : n = 0
  · subst n
    have no : i.inBounds 0 = false := by
      rw [← Bool.not_eq_true, JSNumber.bounds_iff]
      simp
    cases t <;> simp only [typed, classify, no, holds] <;> rfl
  · cases ok : i.inBounds n <;> cases t <;>
      simp only [typed, classify, ok, zero, Nat.pos_of_ne_zero zero, holds] <;> rfl

variable {xs : List Int} {i : JSNumber}

private theorem selected_index (k : Key) (bound : xs.length < NativeArray.limit) (i : JSNumber) :
    Outcome.checked .bounds (property? (xs.map Value.big) (k.position xs.length i)) =
      ((Query.index k).select (classify xs.length i)).check xs i := by
  have room : xs.length ≤ 2 ^ 53 := by unfold NativeArray.limit at bound; omega
  rw [property_map _ _ bound]
  by_cases empty : xs.length = 0
  · cases (k.position xs.length i).index? <;>
      simp [Outcome.checked, Query.select, classify, empty, Selection.check]
  have live (n : Nat) (inside : n < xs.length) :
      Outcome.checked .bounds (xs[n]?.map Value.big) =
        .ok ((xs[n]?.map Value.big).getD .undef) := by
    simp [inside, Outcome.checked]
  cases k with
  | first =>
    have zero : (JSNumber.fromBig 0).offset = .integer 0 :=
      JSNumber.offset_integer _ (JSNumber.fromBig_exact 0 (by decide))
    rw [Key.position, show (JSNumber.fromBig 0).index? = some 0 from by decide +kernel, Option.bind_some]
    rw [live 0 (by omega)]
    have selected : (Query.index .first).select (classify xs.length i) = .item .first := by
      cases good : i.inBounds xs.length <;> simp only [classify, good, empty] <;> rfl
    rw [selected, Selection.check, ite_eq_right (by simp), Selection.value, Key.offset, zero, Offset.at_zero]
  | last =>
    have neg : (JSNumber.fromBig (-1)).offset = .integer (-1) :=
      JSNumber.offset_integer _ (JSNumber.fromBig_exact (-1) (by decide))
    have last : ((JSNumber.fromBig xs.length).sub (.fromBig 1)).index? = some (xs.length-1) := by
      exact (JSNumber.difference_index xs.length 1 room (by decide)).trans (ite_eq_left (by omega))
    rw [Key.position, last, Option.bind_some, live (xs.length - 1) (by omega)]
    have selected : (Query.index .last).select (classify xs.length i) = .item .last := by
      cases good : i.inBounds xs.length <;> simp only [classify, good, empty] <;> rfl
    rw [selected, Selection.check, ite_eq_right (by simp), Selection.value, Key.offset, neg, Offset.at_last]
  | argument =>
    cases good : i.inBounds xs.length with
    | true =>
      obtain ⟨n, pos, small⟩ := (i.bounds_iff _).mp good
      rw [Key.position, (i.position_iff n).mpr pos, Option.bind_some, live n small]
      have selected : (Query.index .argument).select (classify xs.length i) = .item .argument := by
        simp only [classify, good, empty]; rfl
      rw [selected, Selection.check, ite_eq_right (by simp), Selection.value, Key.offset,
        i.offset_position n pos, Offset.at_nat]
    | false =>
      have miss : (i.index?.bind fun n => xs[n]?) = none := by
        cases key : i.index? with
        | none => rfl
        | some n =>
          apply List.getElem?_eq_none
          apply Nat.le_of_not_gt
          intro inside
          have yes := (i.bounds_iff _).mpr ⟨n, (i.position_iff n).mp key, inside⟩
          rw [good] at yes
          contradiction
      simp only [Key.position, miss, Query.select, classify, good, empty, Selection.check]
      rfl

private theorem selected_relative (k : Key) (bound : xs.length < NativeArray.limit) (i : JSNumber) :
    run (xs.map Value.big) (.atIndex (k.offset i)) =
      ((Query.relative k).select (classify xs.length i)).value xs i := by
  rw [run, relative_map _ _ bound]
  by_cases empty : xs.length = 0
  · rw [List.eq_nil_of_length_eq_zero empty]
    cases (k.offset i).offset <;> simp [Offset.at?, Query.select, classify, Selection.value]
  · cases good : i.inBounds xs.length <;>
      simp only [classify, empty, good, Query.select, Selection.value] <;> rfl

theorem Query.model (q : Query) (bound : xs.length < NativeArray.limit) (i : JSNumber) :
    let selected := q.select (classify xs.length i)
    q.eval (xs.map Value.big) i = selected.value xs i ∧
      (q.term xs i).execute = selected.check xs i := by
  induction q with
  | length =>
    simp only [eval, run, size_map]
    exact ⟨rfl, rfl⟩
  | absent => exact ⟨rfl, rfl⟩
  | relative k =>
    have safe : (Query.relative k).select (classify xs.length i) ≠ .unsafeIndex := by
      rw [select]
      split <;> simp
    refine ⟨selected_relative k bound i, ?_⟩
    rw [Selection.check, ite_eq_right safe, ← selected_relative k bound]
    rw [← at_term Value.big xs bound (k.offset i)]
    rfl'
  | index k =>
    have reduced := selected_index k bound i
    constructor
    · rw [eval, run, List.length_map]
      have same := congrArg recover reduced
      rw [recover_checked, Selection.check] at same
      split at same
      · rename_i fault
        rw [fault]
        exact Option.some.inj same
      · exact Option.some.inj same
    · rw [term, Term.execute_unary, ← reduced]
      cases k with
      | first => exact literal_term Value.big xs bound 0 (by decide)
      | last => exact end_term Value.big xs bound 1 (by decide) |>.trans (by rw [size_map]; rfl)
      | argument => exact number_term Value.big xs bound i
  | branch test yes no yh nh =>
    have valid : (xs.map Value.big).length < NativeArray.limit := by simpa using bound
    rw [select, eval, test.agrees _ valid, List.length_map, term, Term.execute_branch,
      Term.execute_ret, test.classified]
    cases test.holds (classify xs.length i) <;> assumption

theorem Query.corresponds (q : Query) (bound : xs.length < NativeArray.limit) (i : JSNumber) :
    recover (q.term xs i).execute = some (q.eval (xs.map Value.big) i) := by
  obtain ⟨runtime, typed⟩ := q.model bound i
  rw [typed, runtime, Selection.check]
  split
  · rename_i fault
    rw [fault]
    rfl
  · rfl

end ECMA.Arrays
