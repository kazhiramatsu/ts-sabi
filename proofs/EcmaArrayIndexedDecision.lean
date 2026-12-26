import EcmaArrayIndexedWindow

namespace ECMA.Arrays.Indexed

/- Each stage sees the preceding output at the unchanged index. Build
   one formula for the pointwise error in the whole map pipeline.
   Formula evaluation is total, so dead inputs need no effect model. -/

def Formula.replaceInput (seed : Formula) : Formula → Formula
  | .input => seed
  | .neg a => .neg (Formula.replaceInput seed a)
  | .add a b => .add (Formula.replaceInput seed a) (Formula.replaceInput seed b)
  | .sub a b => .sub (Formula.replaceInput seed a) (Formula.replaceInput seed b)
  | .mul a b => .mul (Formula.replaceInput seed a) (Formula.replaceInput seed b)
  | .branch op a b t e => .branch op (Formula.replaceInput seed a) (Formula.replaceInput seed b)
      (Formula.replaceInput seed t) (Formula.replaceInput seed e)
  | other => other

def combine (prior : Formula) : List Stage → Formula
  | [] => prior
  | stage :: rest => combine (Formula.replaceInput prior stage.body) rest

def File.errorFormula (f : File) := Formula.sub (combine .input f.stages) f.spec

theorem Formula.replaced (seed expr : Formula) (c : Int) (i : Nat) (x : Int) :
    (Formula.replaceInput seed expr).value c i x = expr.value c i (seed.value c i x) := by
  induction expr <;> simp_all [replaceInput,value]

theorem combined (stages : List Stage) (prior : Formula) (c : Int) (i : Nat) (x : Int) :
    (combine prior stages).value c i x = applyStages c i (prior.value c i x) stages := by
  induction stages generalizing prior with
  | nil => rfl
  | cons stage rest ih => rw [combine,ih,Formula.replaced,applyStages]

theorem File.difference (f : File) (c : Int) (i : Nat) (x : Int) :
    f.errorFormula.value c i x = f.test c i x - f.expected c i x := by
  rw [errorFormula,Formula.value,combined,Formula.value]
  rfl

/- Split only at guard cuts that strictly shorten the interval. A cut
   may be repeated or out of range. The traversal order guarantees
   the shortest failing length independently of the order of the cuts. -/
def Formula.partition (expr : Formula) : List Nat → Nat → Nat → Option Counterexample
  | [],l,h => (expr.specialize l).window l h
  | k :: ks,l,h =>
    if l < k ∧ k < h then
      match expr.partition ks l k with
      | some bad => some bad
      | none => expr.partition ks k h
    else expr.partition ks l h

def Covers (expr : Formula) (l h : Nat) (cuts : List Nat) :=
   ∀ k ∈ expr.cuts, l < k → k < h → k ∈ cuts

def File.supported (f : File) := f.errorFormula.supported

def File.search (f : File) :=
  f.errorFormula.partition f.errorFormula.cuts 0 Sparse.maxLength

def File.decideAll (f : File) := f.supported && f.search.isNone

variable {expr : Formula} {l h k i : Nat} {cuts : List Nat} {f : File} {c x : Int}

theorem Formula.partition_correct (ok : expr.supported = true) (all : Covers expr l h cuts) :
    Window expr l h (expr.partition cuts l h) := by
  induction cuts generalizing l h with
  | nil =>
    apply uniform_window ok
    intro b mem
    by_cases le : b ≤ l
    · exact .inl le
    by_cases ge : h ≤ b
    · exact .inr ge
    exact False.elim (List.not_mem_nil (all b mem (by omega) (by omega)))
  | cons k ks ih =>
    have remaining (j : Nat) (mem : j ∈ expr.cuts) (left : l < j) (right : j < h)
        (different : j ≠ k) : j ∈ ks :=
      (List.mem_cons.mp (all j mem left right)).resolve_left different
    rw [partition]
    split
    next splitAt =>
      have left := ih (l := l) (h := k) (fun j mem low high =>
        remaining j mem low (by omega) (by omega))
      have right := ih (l := k) (h := h) (fun j mem low high =>
        remaining j mem (by omega) high (by omega))
      cases earlier : expr.partition ks l k with
      | some triple =>
        rw [earlier] at left
        obtain ⟨c,i,x⟩ := triple
        obtain ⟨low,hi,diff,prior⟩ := left
        exact ⟨low,by omega,diff,prior⟩
      | none =>
        rw [earlier,Window] at left
        change Window expr l h (expr.partition ks k h)
        cases later : expr.partition ks k h with
        | none =>
          rw [later,Window] at right
          intro j a b
          by_cases small : j < k
          · exact left j a small
          · exact right j (by omega) b
        | some triple =>
          rw [later] at right
          obtain ⟨c,i,x⟩ := triple
          obtain ⟨low,hi,diff,prior⟩ := right
          refine ⟨by omega,hi,diff,fun j a b => ?_⟩
          by_cases small : j < k
          · exact left j a small
          · exact prior j (by omega) b
    next => exact ih (fun j mem low high => remaining j mem low high (by omega))

theorem File.search_correct (ok : f.supported = true) :
    Window f.errorFormula 0 Sparse.maxLength f.search :=
  Formula.partition_correct ok (fun _ mem _ _ => mem)

theorem File.complete (ok : f.supported = true) (found : f.search = none) :
    ∀ (c : Int) (i : Nat) (x : Int), i + 1 < NativeArray.limit → f.test c i x = f.expected c i x := by
  have good := File.search_correct ok
  rw [found,Window] at good
  intro c i x valid
  have inside : i < Sparse.maxLength := by
    unfold NativeArray.limit at valid
    unfold Sparse.maxLength
    omega
  have agree := good i (Nat.zero_le _) inside c x
  rw [difference] at agree
  omega

theorem File.shortest (ok : f.supported = true) (found : f.search = some (c,i,x)) :
    i + 1 < NativeArray.limit ∧ f.test c i x ≠ f.expected c i x ∧
      ∀ j, j < i → ∀ d y, f.test d j y = f.expected d j y := by
  have result := File.search_correct ok
  rw [found,Window] at result
  obtain ⟨_,hi,neq,prior⟩ := result
  rw [difference] at neq
  unfold Sparse.maxLength at hi
  unfold NativeArray.limit
  refine ⟨by omega,by omega,fun j lt d y => ?_⟩
  have eq := prior j (Nat.zero_le _) lt d y
  rw [difference] at eq
  omega

end ECMA.Arrays.Indexed
