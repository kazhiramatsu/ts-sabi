import EcmaArrayThreshold

namespace ECMA.Arrays.Threshold

/- Completing the square turns a quadratic sign test into an integer
   interval. Using the discriminant and discriminant minus one keeps
   equality distinct from both strict orders. -/
structure Quad where
  a : Int
  b : Int
  d : Int

def Quad.eval (q : Quad) (x : Int) := x*x*q.a + x*q.b + q.d

def Quad.negative (q : Quad) : Quad := ⟨-q.a,-q.b,-q.d⟩
def Quad.plus (q p : Quad) : Quad := ⟨q.a+p.a,q.b+p.b,q.d+p.d⟩
def Quad.scale (q : Quad) (k : Int) : Quad := ⟨q.a*k,q.b*k,q.d*k⟩
def Quad.disc (q : Quad) := q.b*q.b - 4*q.a*q.d

def intervalCuts (m b d : Int) :=
  lineCuts m (b - (d.toNat.sqrt : Int)) ++ lineCuts m (b + (d.toNat.sqrt : Int))

def Quad.upCuts (q : Quad) :=
  intervalCuts (2*q.a) q.b q.disc ++ intervalCuts (2*q.a) q.b (q.disc-1)

def Quad.cuts (q : Quad) :=
  if q.a = 0 then lineCuts q.b q.d
  else if q.a < 0 then q.negative.upCuts else q.upCuts

theorem Quad.eval_negative (q : Quad) (x : Int) : q.negative.eval x = -q.eval x := by
  simp only [negative,eval,Int.mul_neg]
  omega

theorem Quad.eval_plus (q p : Quad) (x : Int) : (q.plus p).eval x = q.eval x + p.eval x := by
  simp only [plus,eval,Int.mul_add]
  omega

theorem Quad.eval_scale (q : Quad) (k x : Int) : (q.scale k).eval x = q.eval x * k := by
  simp only [scale,eval,Int.add_mul,Int.mul_assoc]

theorem Quad.square (q : Quad) (x : Int) :
    (x*(2*q.a)+q.b)*(x*(2*q.a)+q.b) = 4*q.a*q.eval x + q.disc := by
  unfold eval disc
  grind

variable {m b d x y : Int} {q : Quad}

theorem interval_stable (h : Region (intervalCuts m b d) x y) :
    (x*m+b)*(x*m+b) ≤ d ↔ (y*m+b)*(y*m+b) ≤ d := by
  have high := (line_same h.append.1).2
  have low := (line_same h.append.2).1
  rw [square_bound,square_bound]
  omega

theorem Quad.up_stable (positive : 0 < q.a) (h : Region q.upCuts x y) :
    SameSign (q.eval x) (q.eval y) := by
  have weak := interval_stable h.append.1
  have strict := interval_stable h.append.2
  rw [q.square x,q.square y] at weak strict
  have factor : 0 < 4*q.a := by omega
  have xneg : q.eval x < 0 ↔ 4*q.a*q.eval x < 0 := by
    simpa using (Int.mul_lt_mul_left factor (b := q.eval x) (c := 0)).symm
  have yneg : q.eval y < 0 ↔ 4*q.a*q.eval y < 0 := by
    simpa using (Int.mul_lt_mul_left factor (b := q.eval y) (c := 0)).symm
  have xpos : 0 < q.eval x ↔ 0 < 4*q.a*q.eval x := by
    simpa using (Int.mul_lt_mul_left factor (b := 0) (c := q.eval x)).symm
  have ypos : 0 < q.eval y ↔ 0 < 4*q.a*q.eval y := by
    simpa using (Int.mul_lt_mul_left factor (b := 0) (c := q.eval y)).symm
  unfold SameSign
  omega

theorem Quad.stable (h : Region q.cuts x y) : SameSign (q.eval x) (q.eval y) := by
  unfold cuts at h
  split at h
  next zero => simpa [eval,zero] using line_same h
  next =>
    split at h
    next =>
      have positive : 0 < q.negative.a := by simp [negative]; omega
      have result := up_stable positive h
      rw [eval_negative,eval_negative] at result
      exact SameSign.neg result
    next => exact up_stable (by omega) h

end ECMA.Arrays.Threshold
