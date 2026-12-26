import EcmaArrayRangeRead

/- Boundary sampling is only for finding a counterexample. Every reported
   triple is rechecked as a closed inequality. Failure to find one gives
   no proof of correctness. The certificate below specifies the input
   data, returned and expected values, and the full failed postcondition. -/
namespace ECMA.Arrays.Sparse.RangeOps

def File.marker (f : File) (c : Int) (n i : Nat) := separate (f.pick c n i) (f.expect c n i)

def File.actual (f : File) (c : Int) (n i : Nat) := (f.marker c n i).read (f.pick c n i)

def File.wanted (f : File) (c : Int) (n i : Nat) := (f.marker c n i).read (f.expect c n i)

structure IndexFailure (ts js : List Nat) (f : File) (c : Int) (n i : Nat) : Prop where
  legal : n < NativeArray.limit
  inside : i < n
  changed : (f.marker c n i).index < n
  unequal : f.actual c n i ≠ f.wanted c n i
  violates :
    let xs := (f.marker c n i).input n
    xs.length = n ∧ ∃ ys zs, (f.typed xs c).execute = .ok ys ∧ f.output xs c = some ys ∧
      f.spec.output xs c = some zs ∧ ys[i]? = some (f.actual c n i) ∧ zs[i]? = some (f.wanted c n i) ∧
      (f.post xs c ys).execute = .ok false ∧ f.checked xs c ys = some false ∧
      check ts js xs c = some false

variable {ts js : List Nat} {f : File} {c : Int} {n i : Nat}

theorem sample_at (m : Marker) (steps : List Step) (c : Int) (inside : i < n) :
    (applySteps (m.input n) c steps)[i]? = some (m.read (pickAt c n steps i)) := by
  have bound : i < (m.input n).length := by rw [Marker.length]; exact inside
  rw [index_steps c steps bound, Marker.length, Marker.lookup m (pick_inside steps c inside)]

theorem Corresponds.bad_index (pair : Corresponds ts js f) (c : Int) (n i : Nat)
    (valid : n < NativeArray.limit) (inside : i < n) (mismatch : f.pick c n i ≠ f.expect c n i) :
    IndexFailure ts js f c n i := by
  have diff : f.actual c n i ≠ f.wanted c n i := separated mismatch
  refine ⟨valid,inside,marker_bound inside (pick_inside _ _ inside) (pick_inside _ _ inside),diff,?_⟩
  let m := f.marker c n i
  let xs := m.input n
  let ys := applySteps xs c f.edit.steps
  let zs := applySteps xs c f.spec.steps
  have legal : xs.length < NativeArray.limit := (m.length n).symm ▸ valid
  have out : f.output xs c = some ys := f.returns c legal
  have left : ys[i]? = some (f.actual c n i) := sample_at m f.edit.steps c inside
  have right : zs[i]? = some (f.wanted c n i) := sample_at m f.spec.steps c inside
  have different : ys ≠ zs := by
    intro same
    rw [same, right] at left
    exact diff (Option.some.inj left.symm)
  have bad : f.test xs c ys = false := by
    rw [Bool.eq_false_iff, ne_eq, f.test_iff]
    exact different
  obtain ⟨checked,typed⟩ := f.checks c legal (legal_steps f.edit.steps c legal)
  rw [bad] at checked typed
  refine ⟨m.length n,ys,zs,Term.execute_ret _,out,f.spec.executes xs legal c,left,right,typed,checked,?_⟩
  have fail : f.judge xs c = false := by rw [File.judge,out,Option.any_some,checked]; rfl
  change check ts js xs c = some false
  simp [check, NativeArray.valid, legal, _root_.guard, readPair_iff.mpr pair, fail]

theorem IndexFailure.refutes (bad : IndexFailure ts js f c n i) : ¬ ProgramCorrect ts js := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rejected⟩ := bad.violates
  exact failed_at _ _ rejected

private def offsets : Step → List Nat
  | .reverse | .toReversed => []
  | .copyWithin target start stop =>
    [target.offset.natAbs,start.offset.natAbs] ++ stop.toList.map fun x => x.offset.natAbs
  | .fill _ start stop => start.offset.natAbs :: stop.toList.map fun x => x.offset.natAbs

private def nearby (x : Nat) := [x-1,x,x+1]

def File.lengths (f : File) : List Nat :=
  let points := ((f.edit.steps ++ f.spec.steps).flatMap offsets).eraseDups
  let pairs := points.flatMap fun a => points.flatMap fun b => [a+b,a-b]
  let lengths := [1,2,3,4,maxLength] ++ (points ++ pairs).flatMap nearby
  (lengths.filter fun n => 0 < n && n ≤ maxLength).eraseDups.mergeSort (· ≤ ·)

private def carry (n : Nat) (seen : List Nat) : Step → List Nat
  | .reverse | .toReversed => seen.map (fun i => n-1-i)
  | .fill _ start stop => (seen ++ nearby (start.position n) ++ nearby (stopAt n stop)).eraseDups
  | .copyWithin target start stop =>
    let r := range n target start stop
    let preimage := (seen.filter fun i => r.source ≤ i && i < r.source+r.count).map
      fun i => r.target + (i-r.source)
    (seen ++ preimage ++ nearby r.target ++ nearby (r.target+r.count)).eraseDups

def File.indices (f : File) (n : Nat) : List Nat :=
  let points := fun (b : Body) => b.steps.foldl (carry n) [0,n-1]
  ((points f.edit ++ points f.spec).filter (· < n)).eraseDups.mergeSort (· ≤ ·)

def File.findMismatch (f : File) (captures : List Int) : Option (Int × Nat × Nat) :=
  f.lengths.findSome? fun n =>
    (f.indices n).findSome? fun i =>
      captures.findSome? fun c =>
        if f.pick c n i = f.expect c n i then none else some (c,n,i)

theorem failed_symbolic (c : Int) (n i : Nat) (parsed : readPair ts js = some f)
    (valid : n < NativeArray.limit) (inside : i < n) (mismatch : f.pick c n i ≠ f.expect c n i) :
    ¬ ProgramCorrect ts js :=
  ((readPair_iff.mp parsed).bad_index c n i valid inside mismatch).refutes

end ECMA.Arrays.Sparse.RangeOps
