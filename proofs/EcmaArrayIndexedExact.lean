import EcmaArrayIndexedDecision

namespace ECMA.Arrays.Indexed

/- For a supported pipeline a failed check has a shortest witness
   consisting solely of repetitions of one element. A typed and a JS
   execution are both supplied, together with every prior length. -/
def witnessInput (i : Nat) (x : Int) := List.replicate (i+1) x

structure ShortestFailure (ts js : List Nat) (f : File) (c : Int) (i : Nat) (x : Int) : Prop where
  legal : i+1 < NativeArray.limit
  different : f.test c i x ≠ f.expected c i x
  violates :
    let xs := witnessInput i x
    xs.length = i+1 ∧ ∃ ys, (f.typed xs c).execute = .ok ys ∧ f.execute xs c = .ok ys ∧
      ys.length = i+1 ∧ ys[i]? = some (f.test c i x) ∧
      (f.post xs c ys).execute = .ok false ∧ f.checked xs c ys = .ok false ∧
      check ts js xs c = some false
  shorter : ∀ xs : List Int, xs.length ≤ i → ∀ d, check ts js xs d = some true

variable {ts js : List Nat} {f : File} {c x : Int} {i : Nat}

theorem ShortestFailure.refutes (bad : ShortestFailure ts js f c i x) :
    ¬ ProgramCorrect ts js := by
  obtain ⟨_,_,_,_,_,_,_,_,rejected⟩ := bad.violates
  exact failed_at _ _ rejected

theorem witness_shortest (parsed : readPair ts js = some f) (valid : i+1 < NativeArray.limit)
    (diff : f.test c i x ≠ f.expected c i x)
    (earlier : ∀ j, j < i → ∀ d y, f.test d j y = f.expected d j y) :
    ShortestFailure ts js f c i x := by
  refine ⟨valid,diff,?_,?_⟩
  · let xs := witnessInput i x
    let ys := xs.mapIdx (f.test c)
    have count : xs.length = i+1 := List.length_replicate
    have count' : ys.length = i+1 := List.length_mapIdx.trans count
    have legal : xs.length < NativeArray.limit := count.symm ▸ valid
    have small : ys.length < NativeArray.limit := count'.symm ▸ valid
    have source : xs[i]? = some x := by simp [xs,witnessInput]
    have actual : ys[i]? = some (f.test c i x) := by rw [List.getElem?_mapIdx,source]; rfl
    have failed : ((ys.length == xs.length) && f.spec.all c xs ys) = false := by
      rw [Bool.eq_false_iff,ne_eq,Formula.all_iff]
      intro correct
      rw [correct,List.getElem?_mapIdx,source] at actual
      exact diff (Option.some.inj actual.symm)
    have checked := f.spec.checks c legal small
    have post := f.spec.post_executes (ys := ys) c legal
    rw [failed] at checked post
    have rejected : f.judge xs c = false := by
      rw [File.judge, File.output, f.executes c legal]
      change (some ys).any (fun out => (f.checked xs c out).toOption == some true) = false
      rw [Option.any_some, File.checked,checked]
      rfl
    refine ⟨count,ys,f.typed_executes c legal,f.executes c legal,count',actual,post,checked,?_⟩
    change check ts js xs c = some false
    simp [check,NativeArray.valid,parsed,legal,_root_.guard,rejected]
  · intro xs short d
    have legal : xs.length < NativeArray.limit := by omega
    have ok := (f.pointwise d legal).mpr (fun j inside => earlier j (by omega) d _)
    simp [check,NativeArray.valid,parsed,legal,_root_.guard,ok]

theorem search_failure (parsed : readPair ts js = some f) (ok : f.supported = true)
    (found : f.search = some (c,i,x)) : ShortestFailure ts js f c i x := by
  obtain ⟨legal,diff,prior⟩ := File.shortest ok found
  exact witness_shortest parsed legal diff prior

theorem search_none_iff (parsed : readPair ts js = some f) (ok : f.supported = true) :
    f.search = none ↔ ProgramCorrect ts js := by
  constructor
  · exact fun found => (characterize parsed).mpr (File.complete ok found)
  · intro all
    cases found : f.search with
    | none => rfl
    | some triple =>
      obtain ⟨a,k,b⟩ := triple
      exact False.elim ((search_failure parsed ok found).refutes all)

theorem decideAll_correct (parsed : readPair ts js = some f) (ok : f.supported = true) :
    f.decideAll = true ↔ ProgramCorrect ts js := by
  rw [File.decideAll,Bool.and_eq_true,ok,eq_self,true_and,Option.isNone_iff_eq_none]
  exact search_none_iff parsed ok

theorem proved_supported (parsed : readPair ts js = some f) (accepted : f.decideAll = true) :
    ProgramCorrect ts js :=
  (decideAll_correct parsed ((Bool.and_eq_true _ _).mp accepted).1).mp accepted

theorem refuted_supported (parsed : readPair ts js = some f) (ok : f.supported = true)
    (failed : f.decideAll = false) : ¬ ProgramCorrect ts js := by
  intro correct
  rw [(decideAll_correct parsed ok).mpr correct] at failed
  contradiction

end ECMA.Arrays.Indexed
