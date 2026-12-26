import RegExpIndexRuntime
import RegExpProduct

namespace ECMA.RegExp.Position
open JSText Index

/- ECMA-262 (2025), §§22.1.3.13, 22.2.6.2, 22.2.6.8, 22.2.7.2.
   For an unmodified literal without global or sticky flags, both exec
   and String.prototype.match through @@match inspect a string starting
   at zero. A successful match exposes its starting UTF-16 offset as
   .index. Captures, groups and the matched substring are not observed
   here. The source expression uses optional chaining and ?? -1. -/
inductive Method where
  | exec
  | matchString
  deriving DecidableEq, Repr

structure Literal where
  plan : Ordered
  unicode : Bool
  multiline : Bool
  project : Bool
  deriving DecidableEq, Repr

def Literal.matcher (r : Literal) : Matcher :=
  ⟨r.plan,r.unicode,r.multiline,false,false,r.project⟩

def Literal.query (r : Literal) : Query :=
  ⟨r.plan.erase,false,r.unicode,r.multiline,r.project⟩

def Literal.codes (r : Literal) (xs : Units) := decode r.unicode (Case.input r.project xs)

def Literal.exec (r : Literal) (xs : Units) : Option Found := r.matcher.hit xs ⟨.ord 0,true⟩

def Literal.call (r : Literal) (method : Method) (xs : Units) : Option Found :=
  match method with
  | .exec => r.exec xs
  | .matchString => r.exec xs

def Literal.index (r : Literal) (method : Method) (xs : Units) : Int :=
  match r.call method xs with
  | none => -1
  | some hit => ↑(xs.length - units hit.first.tail)

/- State the specification directly via matching at an arbitrary valid
   cursor. In Unicode mode only offsets at code point boundaries qualify. -/
def Literal.Starts (r : Literal) (xs : Units) (i : Nat) : Prop :=
  ∃ head tail b rest, r.codes xs = head ++ tail ∧ units head = i ∧
    r.plan.erase.Matches r.multiline outside (r.codes xs)
      (cursor r.multiline outside head) tail b rest

def Literal.Returns (r : Literal) (xs : Units) (out : Int) : Prop :=
  (out = -1 ∧ ∀ i, ¬r.Starts xs i) ∨
  ∃ i : Nat, out = (i : Int) ∧ r.Starts xs i ∧ ∀ j, r.Starts xs j → i ≤ j

theorem Literal.call_eq (r : Literal) (method : Method) (xs : Units) :
    r.call method xs = r.exec xs := by cases method <;> rfl

theorem Literal.exec_scan (r : Literal) (xs : Units) :
    r.exec xs = r.plan.scan r.multiline false (r.codes xs) ⟨outside,r.codes xs⟩ := by
  have zero : r.matcher.offset ⟨.ord 0,true⟩ = 0 := rfl
  rw [exec,Matcher.hit,zero,Matcher.probe,locate_start,Option.bind_some]
  rfl

theorem Literal.index_found (r : Literal) (method : Method) (xs : Units) :
    decide (0 ≤ r.index method xs) = r.query.test xs := by
  rw [index,call_eq]
  have same := r.matcher.unshifted xs ⟨.ord 0,true⟩ rfl rfl
  change (r.exec xs).isSome = r.plan.erase.testWith r.unicode r.multiline (Case.input r.project xs) at same
  simp only [query,Query.test,← same]
  cases r.exec xs <;> simp

theorem Literal.exec_exists (r : Literal) (xs : Units) :
    (r.exec xs).isSome = true ↔ ∃ i, r.Starts xs i := by
  rw [exec_scan,Ordered.scan_hit]
  constructor
  · rintro ⟨pre,t,b,v,h,run⟩
    exact ⟨_,pre,t,b,v,h,rfl,run⟩
  · rintro ⟨_,pre,t,b,v,h,_,run⟩
    exact ⟨pre,t,b,v,h,run⟩

theorem Literal.bounds (r : Literal) (method : Method) (xs : Units) :
    r.index method xs = -1 ∨ 0 ≤ r.index method xs ∧ r.index method xs ≤ xs.length := by
  unfold index
  split <;> omega

theorem Literal.exact_number (r : Literal) (method : Method) (xs : Units) (legal : Valid xs) :
    (JSNumber.fromBig (r.index method xs)).toBig? = some (r.index method xs) := by
  apply JSNumber.toBig_fromBig
  change xs.length < 2 ^ 53 at legal
  have bounds := r.bounds method xs
  omega


theorem first_success {p : Ordered} {m : Bool} {full : Codes} {hit : Found}
    {a : Context} {tail : Codes} {before : Codes} {last : Pos}
    (ok : Pos.Valid m full ⟨a,before ++ tail⟩)
    (found : p.scan m false full ⟨a,before ++ tail⟩ = some hit)
    (other : Path m full p.erase ⟨cursor m a before,tail⟩ last) :
    units tail ≤ units hit.first.tail := by
  induction before generalizing a with
  | nil =>
      have success : p.attempt m full ⟨a,tail⟩ ≠ none :=
        fun h => (p.attempt_none _ _ _ ok).mp h last other
      obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp success
      have first : p.scan m false full ⟨a,tail⟩ = some v := by
        change (positions m a tail).findSome? (p.attempt m full) = _
        cases tail <;> rw [positions,List.findSome?_cons,h] <;> rfl
      obtain rfl := Option.some.inj (first.symm.trans found)
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
      exact Nat.le_refl _
  | cons u pre ih =>
      change (positions m a (u :: (pre ++ tail))).findSome? (p.attempt m full) = _ at found
      rw [positions,List.findSome?_cons] at found
      cases attempt : p.attempt m full ⟨a,u :: (pre ++ tail)⟩ with
      | some value =>
          rw [attempt] at found
          obtain rfl := Option.some.inj found
          obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp attempt
          simp only [units,units_append]
          omega
      | none =>
          rw [attempt] at found
          exact ih (a := mark m u) (ok.advance ⟨[u],rfl,rfl⟩) found other


theorem Literal.returns (r : Literal) (method : Method) (xs : Units) :
    r.Returns xs (r.index method xs) := by
  rw [index,call_eq]
  cases h : r.exec xs with
  | none =>
      refine .inl ⟨rfl,fun i run => ?_⟩
      have ok := (r.exec_exists xs).mpr ⟨i,run⟩
      rw [h] at ok
      contradiction
  | some hit =>
      rw [exec_scan] at h
      obtain ⟨mem,run⟩ := Ordered.scan_sound h ⟨[],rfl,rfl⟩
      obtain ⟨head,eq,ctx⟩ := (positions_iff ..).mp mem
      change r.codes xs = head ++ hit.first.tail at eq
      change hit.first.start = cursor r.multiline outside head at ctx
      have size : units (r.codes xs) = xs.length := projected_width _ _ _
      have length := size
      rw [eq,units_append] at length
      refine .inr ⟨units head,?_,?_,?_⟩
      · simp only
        omega
      · exact ⟨head,hit.first.tail,hit.last.start,hit.last.tail,eq,rfl,ctx ▸ run⟩
      · rintro _ ⟨other,tail,b,rest,full,rfl,path⟩
        have ge : units tail ≤ units hit.first.tail := by
          apply first_success (p := r.plan) (m := r.multiline)
            (full := r.codes xs) (a := outside) (before := other) (last := ⟨b,rest⟩)
          · exact ⟨[],full,rfl⟩
          · rw [← full]
            exact h
          · exact path
        rw [full,units_append] at size
        omega

theorem Literal.Returns.unique {r : Literal} {xs : Units} {i j : Int}
    (a : r.Returns xs i) (b : r.Returns xs j) : i = j := by
  rcases a with ⟨rfl,missing⟩ | ⟨n,rfl,found,first⟩ <;>
    rcases b with ⟨rfl,absent⟩ | ⟨k,rfl,other,prior⟩
  · rfl
  · exact False.elim (missing _ other)
  · exact False.elim (absent _ found)
  · rw [Nat.le_antisymm (first _ other) (prior _ found)]

theorem Literal.returns_iff (r : Literal) (method : Method) (xs : Units) (i : Int) :
    r.Returns xs i ↔ r.index method xs = i := by
  constructor
  · exact (r.returns method xs).unique
  · rintro rfl
    exact r.returns method xs

theorem Literal.matched_span {r : Literal} {method : Method} {xs : Units} {hit : Found}
    (h : r.call method xs = some hit) :
    ∃ pre taken, r.codes xs = pre ++ taken ++ hit.last.tail ∧
      hit.first.tail = taken ++ hit.last.tail ∧ r.index method xs = (units pre : Int) ∧
      units pre + units taken ≤ xs.length := by
  rw [index,h]
  rw [call_eq] at h
  obtain ⟨head,skip,taken,all,part,_,_,_,_⟩ := r.matcher.span xs ⟨.ord 0,true⟩ hit h
  have len := projected_width r.matcher.unicode r.matcher.project xs
  rw [all,units_append,units_append] at len
  refine ⟨head ++ skip,taken,all,part,?_,by omega⟩
  simp only
  rw [part,units_append]
  omega

end ECMA.RegExp.Position
