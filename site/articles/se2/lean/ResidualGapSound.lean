import SE2Conjugate.ResidualRootGap
import SE2Conjugate.ResidualGapArithmetic

noncomputable section
namespace SE2Inverse.Trial.Chart

/-- Convert an exported fixed-point integer to its physical value. -/
def GapWitness.realValue (v : Int) : ℝ := (v:ℝ)/(2^64:ℝ)

private theorem controls_mono {c b a C B A l u : ℝ} (hl : 0≤l) (hu : 0≤u)
    (hc : c≤C) (hb : b≤B) (ha : a≤A) (test : quadraticControls c b a l u) :
    quadraticControls C B A l u := by
  obtain ⟨H,M,U⟩ := test
  refine ⟨H.trans_le ?_,M.trans_le ?_,U.trans_le ?_⟩ <;> gcongr

private theorem passing {w : GapWitness} (accepted : w.accept=true) :
  let d : Int := 2^64
  let l := w.low
  let u := w.high
  let endValue := fun x => (w.a*x+w.b*d)*x+w.c*d^2
  let midValue := 2*w.c*d^2+w.b*d*(l+u)+2*w.a*l*u
  (0≤l ∧ 0≤u ∧ 0<w.disp ∧ (w.sign=1 ∨ w.sign= -1) ∧
    2*w.disp*l≤(2*w.residual+w.drift)*d ∧
    w.p3≤0 ∧ ((w.p3*u+w.p2*d)*u+w.p1*d^2)*u+w.p0*d^3<0 ∧
    (3*w.p3*u+2*w.p2*d)*u+w.p1*d^2≤0 ∧ 3*w.p3*u+w.p2*d≤0 ∧
    (u≤l ∨ (0<endValue l ∧ 0<midValue ∧ 0<endValue u))) := by
  exact of_decide_eq_true accepted

/-- The gap decisions on an accepted integer row exclude zeros of the
actual quadratic once its signed coefficient enclosure is supplied. -/
theorem dyadic_gap_alternatives (w : GapWitness) (accepted : w.accept=true) {c b a z : ℝ}
    (hc : GapWitness.realValue w.c≤w.sign*c) (hb : GapWitness.realValue w.b≤w.sign*b)
    (ha : GapWitness.realValue w.a≤w.sign*a) (root : c+b*z+a*z^2=0) :
    z<GapWitness.realValue w.low ∨ GapWitness.realValue w.high≤z := by
  obtain ⟨L,U,_,_,_,_,_,_,_,gap⟩ := passing accepted
  let D : Int := 2^64
  let d : ℝ := D
  have hd : 0<d := by norm_num [d,D]
  have V (v : Int) : GapWitness.realValue v=(v:ℝ)/d := by norm_num [GapWitness.realValue,d,D]
  rw [V,V]
  rcases gap with over | ⟨lo,mid,hi⟩
  · have H : (w.high:ℝ)≤w.low := by exact_mod_cast over
    by_cases h : z<(w.low:ℝ)/d
    · exact Or.inl h
    · exact Or.inr ((div_le_div_of_nonneg_right H hd.le).trans (le_of_not_gt h))
  have pos (v : Int) (h : 0 < (w.a*v+w.b*D)*v+w.c*D^2) :
      0<(w.c:ℝ)/d+(w.b:ℝ)/d*(v/d)+(w.a:ℝ)/d*(v/d)^2 := by
    have H : 0<((w.a:ℝ)*v+w.b*d)*v+w.c*d^2 := by dsimp only [d];exact_mod_cast h
    field_simp [hd.ne'];linarith only [H]
  have M : 0<2*(w.c:ℝ)*d^2+w.b*d*(w.low+w.high:ℝ)+2*w.a*w.low*w.high := by
    dsimp only [d];exact_mod_cast mid
  have test : quadraticControls ((w.c:ℝ)/d) ((w.b:ℝ)/d) ((w.a:ℝ)/d)
      (w.low/d) (w.high/d) := by
    refine ⟨pos _ lo,?_,pos _ hi⟩
    field_simp [hd.ne'];linarith only [M]
  rw [V] at hc hb ha
  have C := controls_mono (div_nonneg (by exact_mod_cast L) hd.le)
    (div_nonneg (by exact_mod_cast U) hd.le) hc hb ha test
  apply bernstein_root_alternatives (Or.inr (Or.inl C))
  linear_combination (w.sign:ℝ)*root

/-- The integer row proves the low-level cutoff inequality using only
an upper displacement and lower bounds on residual and drift. -/
theorem dyadic_low_cutoff (w : GapWitness) (accepted : w.accept=true) {B Q L : ℝ}
    (disp : B≤GapWitness.realValue w.disp) (res : GapWitness.realValue w.residual≤Q)
    (drift : GapWitness.realValue w.drift≤L) : B*GapWitness.realValue w.low≤Q+L/2 := by
  obtain ⟨hl,_,_,_,cut,_⟩ := passing accepted
  let d : ℝ := 2^64
  have hd : 0<d := by norm_num [d]
  have low : 0≤GapWitness.realValue w.low := div_nonneg (by exact_mod_cast hl) hd.le
  apply (mul_le_mul_of_nonneg_right disp low).trans
  apply le_trans _ (add_le_add res (div_le_div_of_nonneg_right drift (by norm_num)))
  have C : 2*(w.disp:ℝ)*w.low≤(2*w.residual+w.drift)*d := by
    dsimp only [d];exact_mod_cast cut
  change (w.disp:ℝ)/d*(w.low/d)≤w.residual/d+(w.drift/d)/2
  field_simp [hd.ne'];linarith only [C]

/-- Every passing row supplies the shifted cubic sign tests for any
actual coefficients lying below its four dyadic upper endpoints. -/
theorem dyadic_cubic_tail (w : GapWitness) (accepted : w.accept=true) {a b c e : ℝ}
    (A : a≤GapWitness.realValue w.p0) (B : b≤GapWitness.realValue w.p1)
    (C : c≤GapWitness.realValue w.p2) (E : e≤GapWitness.realValue w.p3) :
    Nonempty (CubicTailBound a b c e (GapWitness.realValue w.high)) := by
  obtain ⟨_,u,_,_,_,three,zero,one,two,_⟩ := passing accepted
  let d : ℝ := 2^64
  have hd : 0<d := by norm_num [d]
  refine ⟨⟨_,_,_,_,⟨A,B,C,E⟩,div_nonneg (by exact_mod_cast u) hd.le,?_,?_,?_,?_⟩⟩
  · have H : (((w.p3:ℝ)*w.high+w.p2*d)*w.high+w.p1*d^2)*w.high+w.p0*d^3<0 := by
      dsimp only [d];exact_mod_cast zero
    change ((w.p3/d*(w.high/d)+w.p2/d)*(w.high/d)+w.p1/d)*(w.high/d)+w.p0/d<0
    field_simp [hd.ne'];linarith only [H]
  · have H : (3*(w.p3:ℝ)*w.high+2*w.p2*d)*w.high+w.p1*d^2≤0 := by
      dsimp only [d];exact_mod_cast one
    change (3*(w.p3/d)*(w.high/d)+2*(w.p2/d))*(w.high/d)+w.p1/d≤0
    field_simp [hd.ne'];linarith only [H]
  · have H : 3*(w.p3:ℝ)*w.high+w.p2*d≤0 := by dsimp only [d];exact_mod_cast two
    change 3*(w.p3/d)*(w.high/d)+w.p2/d≤0
    field_simp [hd.ne'];linarith only [H]
  · exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast three) hd.le

end SE2Inverse.Trial.Chart
