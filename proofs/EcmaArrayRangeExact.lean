import EcmaArrayRangeDecision

namespace ECMA.Arrays.Sparse.RangeOps

/- Produce a shortest failing array length. A distinguishing capture is
   chosen even if a polynomial difference vanishes on small probes.
   The sparse marker of IndexFailure represents the entire dense input. -/
def Polynomial.nonroot : List Int → Int
  | [] => 1
  | a :: p => if a = 0 then nonroot p else a.natAbs + 1

def Polynomial.probe (p : List Int) : Int :=
  if eval 0 p ≠ 0 then 0
  else if eval 1 p ≠ 0 then 1
  else if eval (-1) p ≠ 0 then -1
  else nonroot p

theorem Polynomial.nonroot_pos (p : List Int) : 0 < nonroot p := by
  induction p with
  | nil => decide
  | cons a p ih => rw [nonroot]; split <;> omega

theorem Polynomial.nonroot_unique (p : List Int) (zero : eval (nonroot p) p = 0) :
    p.all (· == 0) = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [eval,nonroot] at zero
    split at zero
    next eq =>
      subst a
      rw [Int.zero_add] at zero
      have rest := (Int.mul_eq_zero.mp zero).resolve_left (Int.ne_of_gt (nonroot_pos p))
      rw [List.all_cons,ih rest]
      rfl
    next ne =>
      have factor : (↑a.natAbs + 1 : Int) ∣ a := by
        refine ⟨-eval (a.natAbs+1) p,?_⟩
        rw [Int.mul_neg]
        omega
      exact False.elim (ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs factor (by omega)))

theorem Polynomial.probe_unique (p : List Int) (zero : eval (probe p) p = 0) :
    p.all (· == 0) = true := by
  unfold probe at zero
  split at zero
  · contradiction
  split at zero
  · contradiction
  split at zero
  · contradiction
  exact nonroot_unique p zero

def Route.capture : Route → Route → Int
  | .fill e,.fill d =>
      Polynomial.probe (Polynomial.plus (coefficients e) (Polynomial.scale (-1) (coefficients d)))
  | _,_ => 0

def File.captureAt (f : File) (n : Nat) (q : Coord) : Int :=
  match traceBack (.fix n) q f.edit.steps, traceBack (.fix n) q f.spec.steps with
  | some v, some u => v.capture u
  | _,_ => 0

def File.locate (f : File) (n : Nat) : Option (Int × Nat × Nat) := do
  let q ← f.candidates.find? (fun x => !(f.coordinate (.fix n) x))
  return (f.captureAt n q,n,q.compute n)

variable {f : File} {fuel l h n i : Nat} {c : Int} {ts js : List Nat} {u v : Route} {q : Coord}

theorem Route.capture_complete (left : v.regular = true) (right : u.regular = true)
    (eq : v.atLength n (v.capture u) = u.atLength n (v.capture u)) :
    v.agree (.fix n) u = true := by
  cases v <;> cases u <;> try contradiction
  case source.source x y =>
    have same := Pick.source.inj eq
    simp [agree, Coord.single,same]
  case fill.fill e d =>
    have same := Pick.constant.inj eq
    apply Polynomial.probe_unique
    rw [Polynomial.eval_plus, Polynomial.eval_scale, polynomial_value e left,polynomial_value d right]
    rw [capture] at same
    omega

theorem File.locate_none :
    f.locate n = none ↔ f.certificate (.fix n) = true := by
  unfold locate certificate
  cases found : f.candidates.find? _ with
  | none =>
    have all := List.find?_eq_none.mp found
    simp only [Bool.not_eq_true', Bool.not_eq_false] at all
    exact ⟨fun _ => List.all_eq_true.mpr all,fun _ => rfl⟩
  | some q =>
    have failed := List.find?_some found
    have mem := List.mem_of_find?_eq_some found
    constructor
    · intro h; contradiction
    · intro accepted
      rw [List.all_eq_true.mp accepted q mem] at failed
      contradiction

theorem File.coordinate_failure (ok : f.arithmeticOnly = true)
    (bad : f.coordinate (.fix n) q = false) :
    q.compute n < n ∧
      f.pick (f.captureAt n q) n (q.compute n) ≠ f.expect (f.captureAt n q) n (q.compute n) := by
  rw [arithmeticOnly,Bool.and_eq_true] at ok
  rw [coordinate, Coord.single_strict, Coord.compute] at bad
  by_cases inside : q.compute n < n
  · rw [decide_eq_true inside] at bad
    obtain ⟨v,hv⟩ := traceBack_single f.edit.steps n q
    obtain ⟨u,hu⟩ := traceBack_single f.spec.steps n q
    rw [hv,hu] at bad
    obtain ⟨left,lv⟩ := traceBack_sound (Span.at_fix ⟨1,0,by decide⟩ n) ok.1 hv
    obtain ⟨right,rv⟩ := traceBack_sound (Span.at_fix ⟨1,0,by decide⟩ n) ok.2 hu
    refine ⟨inside, fun same => ?_⟩
    rw [pick, expect, captureAt,hv,hu,lv,rv] at same
    have accepted := Route.capture_complete left right same
    exact Bool.noConfusion (accepted.symm.trans bad)
  · rw [decide_eq_false inside] at bad
    contradiction

theorem File.locate_some (ok : f.arithmeticOnly = true) (found : f.locate l = some (c,n,i)) :
    n = l ∧ i < n ∧ f.pick c n i ≠ f.expect c n i := by
  obtain ⟨p,hp,returned⟩ := Option.bind_eq_some_iff.mp found
  have bad := List.find?_some hp
  cases returned
  simp only [Bool.not_eq_true'] at bad
  exact ⟨rfl,File.coordinate_failure ok bad⟩

def File.seek (f : File) : Nat → Nat → Nat → Option (Int × Nat × Nat)
  | 0,l,_ => f.locate l
  | k+1,l,h =>
    if h ≤ l then f.locate l
    else if f.certificate ⟨l,h⟩ then none
    else
      let m := (l+h)/2
      match f.seek k l m with
      | some triple => some triple
      | none => f.seek k (m+1) h

def File.findExact (f : File) := f.seek 32 1 maxLength

def File.outcome (f : File) (l h : Nat) : Option (Int × Nat × Nat) → Prop
  | none => ∀ n, l ≤ n → n ≤ h → f.sameAt n
  | some (c,n,i) => l ≤ n ∧ n ≤ h ∧ i < n ∧ f.pick c n i ≠ f.expect c n i ∧
      ∀ j, l ≤ j → j < n → f.sameAt j

theorem File.locate_correct (ok : f.arithmeticOnly = true) (n : Nat) :
    f.outcome n n (f.locate n) := by
  cases eq : f.locate n with
  | none => exact fun _ a b => File.certificate_sound ok (File.locate_none.mp eq) a b
  | some triple =>
    obtain ⟨c,k,i⟩ := triple
    obtain ⟨rfl,inside,mismatch⟩ := File.locate_some ok eq
    exact ⟨Nat.le_refl _,Nat.le_refl _,inside,mismatch,fun j a b => by omega⟩

theorem File.seek_correct (ok : f.arithmeticOnly = true) (nonempty : l ≤ h) (enough : h-l < 2^fuel) :
    f.outcome l h (f.seek fuel l h) := by
  induction fuel generalizing l h with
  | zero =>
    rw [Nat.pow_zero] at enough
    obtain rfl : h = l := by omega
    exact File.locate_correct ok _
  | succ k ih =>
    rw [seek]
    split
    · obtain rfl : h = l := by omega
      exact File.locate_correct ok _
    split
    next done => exact fun _ a b => File.certificate_sound ok done a b
    next =>
      rw [Nat.pow_succ] at enough
      let m := (l+h)/2
      have left := ih (l := l) (h := m) (by unfold m; omega) (by unfold m; omega)
      have right := ih (l := m+1) (h := h) (by unfold m; omega) (by unfold m; omega)
      have cut : m < h := by unfold m; omega
      change f.outcome l h (match f.seek k l m with
        | some triple => some triple
        | none => f.seek k (m+1) h)
      cases firstCase : f.seek k l m with
      | some triple =>
        rw [firstCase] at left
        obtain ⟨c,n,i⟩ := triple
        obtain ⟨low,high,inside,neq,prior⟩ := left
        exact ⟨low,by omega,inside,neq,prior⟩
      | none =>
        rw [firstCase] at left
        change f.outcome l h (f.seek k (m+1) h)
        cases secondCase : f.seek k (m+1) h with
        | some triple =>
          rw [secondCase] at right
          obtain ⟨c,n,i⟩ := triple
          obtain ⟨low,high,inside,neq,prior⟩ := right
          refine ⟨by omega,high,inside,neq,fun j a b => ?_⟩
          by_cases split : j ≤ m
          · exact left j a split
          · exact prior j (by omega) b
        | none =>
          rw [secondCase] at right
          intro j a b
          by_cases split : j ≤ m
          · exact left j a split
          · exact right j (by omega) b

theorem File.exact_correct (ok : f.arithmeticOnly = true) :
    f.outcome 1 maxLength f.findExact :=
  File.seek_correct ok (by decide) (by decide)

theorem exact_failure (parsed : readPair ts js = some f) (ok : f.arithmeticOnly = true)
    (found : f.findExact = some (c,n,i)) :
    IndexFailure ts js f c n i ∧ ∀ k, k < n → f.sameAt k := by
  have result := File.exact_correct ok
  rw [found] at result
  obtain ⟨_,high,inside,neq,prior⟩ := result
  have legal : n < NativeArray.limit := by
    change n < 4294967296
    unfold maxLength at high
    omega
  refine ⟨(readPair_iff.mp parsed).bad_index c n i legal inside neq, fun k lt => ?_⟩
  by_cases small : 1 ≤ k
  · exact prior k small lt
  · intro x j jlt; omega

theorem exact_none_iff (parsed : readPair ts js = some f) (ok : f.arithmeticOnly = true) :
    f.findExact = none ↔ ProgramCorrect ts js := by
  constructor
  · intro found
    have result := File.exact_correct ok
    rw [found] at result
    apply (characterize parsed).mpr
    intro x n j legal inside
    have high : n ≤ maxLength := by
      change n < 4294967296 at legal
      unfold maxLength
      omega
    exact result n (by omega) high x j inside
  · intro correct
    cases found : f.findExact with
    | none => rfl
    | some triple =>
      obtain ⟨c,n,i⟩ := triple
      exact False.elim ((exact_failure parsed ok found).1.refutes correct)

end ECMA.Arrays.Sparse.RangeOps
