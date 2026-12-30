import SE2Conjugate.RightFoldFace

noncomputable section
namespace SE2Fold.RightFace

def curvature (h : ℝ) := (1-h)^2*(3-4*h*(1-h)^2)

def marginPolynomial (h r : ℝ) :=
  curvature h*r^2+(8*h^3-19*h^2+16*h-6)*r+3*(1-2*h)

/-- On the admissible interval the quadratic lies strictly below the chord
joining its endpoint values, both of which are nonpositive. -/
theorem margin_polynomial_negative {h r : ℝ} (hh : 0<h) (h1 : h<1) (hr : 0<r)
    (low : 1-4*h^2<r) (high : r<1/(1+4*h^2)) : marginPolynomial h r<0 := by
  let l := max 0 (1-4*h^2)
  let u := 1/(1+4*h^2)
  have lr : l<r := max_lt hr low
  have ru : r<u := high
  have den : 0<1+4*h^2 := by positivity
  have top : marginPolynomial h u = -4*h^4*(17*h+3)/(1+4*h^2)^2 := by
    dsimp [u,marginPolynomial,curvature];field_simp;ring
  have upper : marginPolynomial h u<0 := by rw [top];exact div_neg_of_neg_of_pos (by have := pow_pos hh 4; nlinarith [mul_pos (pow_pos hh 4) (by linarith : 0<17*h+3)]) (sq_pos_of_pos den)
  have lower : marginPolynomial h l≤0 := by
    by_cases half : h<1/2
    · have hpos : 0<1-4*h^2 := by nlinarith [mul_pos (show 0<1/2-h by linarith) (show 0<1/2+h by linarith)]
      have eq : marginPolynomial h l =
          -(4*h^4*(1-h)*(3-2*h)*(1-2*h)*(1+4*h*(1-h))) := by
        dsimp [l];rw [max_eq_right hpos.le];unfold marginPolynomial curvature;ring
      rw [eq];apply neg_nonpos.mpr
      have A : 0<3-2*h := by linarith
      have B : 0<1-2*h := by linarith
      have C := sub_pos.mpr h1
      positivity
    · have neg : 1-4*h^2≤0 := by nlinarith [mul_nonneg (show 0≤h-1/2 by linarith) (show 0≤h+1/2 by linarith)]
      simp [l,max_eq_left neg,marginPolynomial];linarith
  have bound : 4*h*(1-h)≤1 := by nlinarith [sq_nonneg (2*h-1)]
  have C : 0<curvature h := by
    unfold curvature
    apply mul_pos (sq_pos_of_pos (sub_pos.mpr h1))
    nlinarith [mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr h1.le)]
  have chord : (u-r)*marginPolynomial h l+(r-l)*marginPolynomial h u-
      (u-l)*marginPolynomial h r=curvature h*(u-r)*(r-l)*(u-l) := by unfold marginPolynomial;ring
  have gap := sub_pos.mpr (lr.trans ru)
  have product := mul_pos (mul_pos (mul_pos C (sub_pos.mpr ru)) (sub_pos.mpr lr)) gap
  have left := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ru).le lower
  have right := mul_neg_of_pos_of_neg (sub_pos.mpr lr) upper
  by_contra! nonneg
  linarith only [chord,product,left,right,mul_nonneg gap.le nonneg]

/-- On the complete normalized ab=1 face the physical margin bounds the
modulus by its boundary value. Both possible orderings with one are covered. -/
theorem full_face_negative {g h s m : ℝ} (hg : 0<g) (hg1 : g<1)
    (hh : 0<h) (hh1 : h<1) (hm : 0<m) (hm1 : m<1) (hs : s^2=1-g^2)
    (margin : m*(1-g^2)^2 ≤ 1-g^2-4*g^2*h^2) :
    Q (1/(g*(1-h))) (g*(1-h)) (-g) s m<0 := by
  by_cases first : g^2 ≤ 1-4*h^2
  · exact face_negative hg hh hm1 first hs
  let r := g^2
  let M := (1-r-4*r*h^2)/(1-r)^2
  have hr : 0<r := sq_pos_of_pos hg
  have hr1 : r<1 := by dsimp [r];nlinarith [mul_pos (sub_pos.mpr hg1) (show 0<1+g by linarith)]
  have den := sq_pos_of_pos (sub_pos.mpr hr1)
  have leM : m≤M := (le_div_iff₀ den).mpr margin
  have rhs : 0<1-r-4*r*h^2 := (mul_pos hm den).trans_le margin
  have high : r<1/(1+4*h^2) := (lt_div_iff₀ (by positivity)).mpr (by nlinarith only [rhs])
  have neg := margin_polynomial_negative hh hh1 hr (lt_of_not_ge first) high
  have eq : (1-r)*faceValue r (1-h) M = -r*h*marginPolynomial h r := by
    dsimp [M,faceValue,marginPolynomial,curvature];field_simp [(sub_pos.mpr hr1).ne'];ring
  have pos : 0<faceValue r (1-h) M := by
    apply pos_of_mul_pos_right (a:=1-r) _ (sub_nonneg.mpr hr1.le)
    rw [eq];exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hh) neg
  have diff : faceValue r (1-h) m-faceValue r (1-h) M =
      (M-m)*(1-r)*(r*(1-h)^2-1)^2 := by unfold faceValue;ring
  have nn := mul_nonneg (mul_nonneg (sub_nonneg.mpr leM) (sub_nonneg.mpr hr1.le)) (sq_nonneg (r*(1-h)^2-1))
  have clear := face_identity hg.ne' (sub_pos.mpr hh1).ne' hs m
  have p : 0<(g*(1-h))^2*(-Q (1/(g*(1-h))) (g*(1-h)) (-g) s m) := by
    rw [clear];change 0<faceValue r (1-h) m;linarith
  exact neg_pos.mp (pos_of_mul_pos_right p (sq_nonneg _))
/-- The non-strict sheet margin S_V ≥ 0 implies the sign directly for the
signed polynomial coordinates, using only ab=1 and b=g(1-h) on this face. -/
theorem signed_face_negative {a b g h s m : ℝ} (hg : 0<g) (hg1 : g<1)
    (hh : 0<h) (hh1 : h<1) (hm : 0<m) (hm1 : m<1)
    (unit : s^2=1-g^2) (face : a*b=1) (coord : b=g*(1-h))
    (sheet : 0 ≤ (1-g^2)*((1-m)/m+g^2)-4*(1+(1-m)/m)*h^2*g^2) :
    Q a b (-g) s m < 0 := by
  have scale : m*((1-g^2)*((1-m)/m+g^2)-4*(1+(1-m)/m)*h^2*g^2) =
      1-g^2-4*g^2*h^2-m*(1-g^2)^2 := by field_simp [hm.ne']; ring
  have nn := mul_nonneg hm.le sheet
  rw [scale] at nn
  have nonzero : b ≠ 0 := coord ▸ (mul_pos hg (sub_pos.mpr hh1)).ne'
  rw [(eq_div_iff nonzero).mpr face,coord]
  exact full_face_negative hg hg1 hh hh1 hm hm1 unit (sub_nonneg.mp nn)
end SE2Fold.RightFace
