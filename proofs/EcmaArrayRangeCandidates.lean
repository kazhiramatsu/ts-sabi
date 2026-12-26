import EcmaArrayRangeCoord

namespace ECMA.Arrays.Sparse.RangeOps

/- Pull both neighbors of every boundary through the preceding steps,
   keeping untouched as well as copied positions. -/
def Index.expr (x : Index) : Coord :=
  if x.offset < 0 then .minus .size (.lit x.offset.natAbs)
  else .lesser (.lit x.offset.toNat) .size

def stopExpr : Option Index → Coord
  | some x => x.expr
  | none => .size

def limitExpr (target start : Index) (stop : Option Index) : Coord :=
  target.expr.plus (.lesser ((stopExpr stop).minus start.expr) (.minus .size target.expr))

def Coord.borders (a b : Coord) : List Coord := [a.minus (.lit 1), a, b.minus (.lit 1), b]

def Coord.image (marks : List Coord) : Step → List Coord
  | .reverse | .toReversed => marks.map reflect
  | .fill _ a b => borders a.expr (stopExpr b) ++ marks
  | .copyWithin t a b =>
    borders t.expr (limitExpr t a b) ++ marks ++ marks.map (fun i => t.expr.plus (i.minus a.expr))

def File.candidates (file : File) :=
  ((Coord.lit 0) :: (.minus .size (.lit 1)) :: file.edit.steps.foldl Coord.image []) ++
    file.spec.steps.foldl Coord.image []

theorem Index.expr_correct (x : Index) (n : Nat) : x.expr.compute n = x.position n := by
  unfold expr position
  split <;> rfl

theorem stopExpr_correct (stop : Option Index) (n : Nat) :
    (stopExpr stop).compute n = stopAt n stop := by
  cases stop
  · rfl
  · exact Index.expr_correct ..

theorem limitExpr_correct (t a : Index) (b : Option Index) (n : Nat) :
    (limitExpr t a b).compute n = t.position n + (range n t a b).count := by
  simp [limitExpr,Coord.compute,Index.expr_correct,stopExpr_correct,range]

theorem Coord.image_correct (m : Step) (marks : List Coord) (n : Nat) :
    (image marks m).map (compute n) = projectMarks n (marks.map (compute n)) m := by
  cases m with
  | reverse | toReversed =>
    simp [image,projectMarks,List.map_map,Function.comp_def,reflect,compute]
  | fill | copyWithin =>
    simp [image,projectMarks,List.map_map,Function.comp_def,borders,edges,transferred,
      compute,Index.expr_correct,stopExpr_correct,limitExpr_correct,range]

theorem Coord.fold_correct (steps : List Step) (marks : List Coord) (n : Nat) :
    (steps.foldl image marks).map (compute n) = steps.foldl (projectMarks n) (marks.map (compute n)) := by
  induction steps generalizing marks with
  | nil => rfl
  | cons step rest ih => rw [List.foldl_cons, List.foldl_cons, ih, image_correct]

theorem File.candidates_correct (file : File) (n : Nat) :
    file.candidates.map (Coord.compute n) = file.points n := by
  simp only [candidates,List.map_append,List.map_cons,Coord.fold_correct]
  rfl

end ECMA.Arrays.Sparse.RangeOps
