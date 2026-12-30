import SE2Conjugate.FoldCertificate

noncomputable section
namespace SE2Fold.RightFace

/-- Reversing all three signed coordinates preserves the fold polynomial. -/
theorem simultaneous_negation (a b c s m : ℝ) :
    Q (-a) (-b) (-c) s m = Q a b c s m := by unfold Q; ring

/-- At the common period end the normalized data have zero fold polynomial. -/
theorem common_end {c : ℝ} (unit : c^2=1) (m : ℝ) :
    Q (-c) (-c) c 0 m = 0 := by
  rcases sq_eq_one_iff.mp unit with h|h <;> rw [h] <;> unfold Q <;> ring

def faceValue (r w m : ℝ) :=
  m*(r-1)*(r*w^2-1)^2+r^2*w^4-3*r^2*w^3+3*r^2*w^2-r*w-r+1

/-- On the boundary ab=1, clearing b squared gives an affine function of m. -/
theorem face_identity {g w s : ℝ} (hg : g≠0) (hw : w≠0) (hs : s^2=1-g^2) (m : ℝ) :
    (g*w)^2 * (-Q (1/(g*w)) (g*w) (-g) s m) = faceValue (g^2) w m := by
  unfold Q faceValue; rw [hs]; field_simp [hg,hw]; ring

/-- The factorization at m=1 and the negative m-slope settle the upper-margin
regime on the ab=1 face without an interval certificate. -/
theorem face_negative {g h s m : ℝ} (hg : 0<g) (hh : 0<h) (hm : m<1)
    (margin : g^2 ≤ 1-4*h^2) (hs : s^2=1-g^2) :
    Q (1/(g*(1-h))) (g*(1-h)) (-g) s m < 0 := by
  let r := g^2
  let w := 1-h
  have hr : 0<r := sq_pos_of_pos hg
  have hr1 : r<1 := by dsimp [r]; nlinarith [sq_pos_of_pos hh]
  have hhalf : h<1/2 := by
    by_contra! far
    nlinarith [mul_nonneg (show 0≤h-1/2 by linarith) (show 0≤h+1/2 by linarith),sq_pos_of_pos hg]
  have hw : 0<w := by dsimp [w]; linarith
  have hw1 : w<1 := by dsimp [w]; linarith
  have rw1 : r*w<1 := (mul_lt_mul_of_pos_left hw1 hr).trans (by simpa using hr1)
  have fneg : r*w^2-2*w+1<0 := calc
    _ ≤ (1-4*h^2)*w^2-2*w+1 := by linarith [mul_le_mul_of_nonneg_right margin (sq_nonneg w)]
    _ = -(h^2*(3-2*h)*(1-2*h)) := by dsimp [w];ring
    _ < 0 := neg_neg_of_pos (mul_pos (mul_pos (sq_pos_of_pos hh) (by linarith)) (by linarith))
  have fact : faceValue r w 1 = r*w*(r*w-1)*(r*w^2-2*w+1) := by unfold faceValue;ring
  have pos : 0<faceValue r w 1 := by
    rw [fact];exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hr hw) (sub_neg.mpr rw1)) fneg
  have diff : faceValue r w m-faceValue r w 1=(1-m)*(1-r)*(r*w^2-1)^2 := by unfold faceValue;ring
  have nonneg := mul_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hr1.le)) (sq_nonneg (r*w^2-1))
  have cleared := face_identity hg.ne' hw.ne' hs m
  have p : 0<(g*w)^2 * (-Q (1/(g*w)) (g*w) (-g) s m) := by rw [cleared];change 0<faceValue r w m;linarith
  exact neg_pos.mp (pos_of_mul_pos_right p (sq_nonneg _))
end SE2Fold.RightFace
