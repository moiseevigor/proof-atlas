import SE2Conjugate.RightFaceComplete

noncomputable section
namespace SE2Fold.RightFace

structure Cubic where
  constant : ℝ
  linear : ℝ
  quadratic : ℝ
  cubic : ℝ

def Cubic.value (p : Cubic) (z : ℝ) :=
  p.constant + z*(p.linear + z*(p.quadratic + z*p.cubic))

def Cubic.slope (p : Cubic) (z : ℝ) :=
  p.linear+2*z*p.quadratic+3*z^2*p.cubic

/-- Coefficients of the certificate numerator, with r=g² and w=1−c.
Keeping the numerator and denominator of m separate avoids rational coefficients. -/
def faceCubic (r c : ℝ) : Cubic :=
  let w := 1-c
  let d := (1-r)^2
  let n := 1-r-4*r*c^2
  ⟨3*r^2*w^3*(n-d),
   d*(r^2*w^4+3*r^2*w^2+3*r*w^2-r*w)+
     n*(r^3*w^4-r^2*w^4-2*r^2*w^3-5*r^2*w^2-3*r*w^2+r*w),
   d*(1-r-3*r*w^2)+n*(-r^2*w^3+3*r^2*w^2+5*r*w^2+2*r*w+r-1),
   -3*r*n*w⟩

/-- Clearing the original fold polynomial on the S_V=0 face gives exactly
the cubic numerator, including its positive scale factor in the open chart. -/
theorem cleared_face_cubic {g c s m : ℝ} (hg : g≠0) (hc : 1-c≠0)
    (unit : s^2=1-g^2) (face : m*(1-g^2)^2=1-g^2-4*g^2*c^2) (z : ℝ) :
    (faceCubic (g^2) c).value z =
      (g*(1-c))^2*(1-g^2)^2*(-Q (z/(g*(1-c))) (g*(1-c)) (-g) s m) := by
  unfold faceCubic Cubic.value Q
  rw [unit,←face]
  field_simp [hg,hc];ring

/-- Cubic Bernstein coefficients on the interval from l to 1. -/
theorem cubic_controls (p : Cubic) (l t : ℝ) :
    p.value ((1-t)*l+t) = (1-t)^3*p.value l +
      3*(1-t)^2*t*(p.value l+(1-l)*p.slope l/3) +
      3*(1-t)*t^2*(p.value 1-(1-l)*p.slope 1/3) + t^3*p.value 1 := by
  unfold Cubic.value Cubic.slope;ring

/-- At z=1 the fourth coefficient is positive by the whole ab=1 face theorem. -/
theorem last_control_positive {g c s m : ℝ} (hg : 0<g) (hg1 : g<1)
    (hc : 0<c) (hc1 : c<1) (hm : 0<m) (hm1 : m<1)
    (unit : s^2=1-g^2) (face : m*(1-g^2)^2=1-g^2-4*g^2*c^2) :
    0<(faceCubic (g^2) c).value 1 := by
  rw [cleared_face_cubic hg.ne' (sub_pos.mpr hc1).ne' unit face]
  have neg := full_face_negative hg hg1 hc hc1 hm hm1 unit face.le
  have hgs : 0<1-g^2 := by nlinarith [mul_pos (sub_pos.mpr hg1) (by linarith : 0<1+g)]
  exact mul_pos (mul_pos (sq_pos_of_pos (mul_pos hg (sub_pos.mpr hc1))) (sq_pos_of_pos hgs)) (neg_pos.mpr neg)

/-- Nonnegativity of the remaining three coefficients suffices at every
point above the lower endpoint, including the upper endpoint. -/
theorem second_face_sign_of_controls {a b g c s m l : ℝ} (hg : 0<g) (hg1 : g<1)
    (hc : 0<c) (hc1 : c<1) (hm : 0<m) (hm1 : m<1)
    (unit : s^2=1-g^2) (face : m*(1-g^2)^2=1-g^2-4*g^2*c^2)
    (coord : b=g*(1-c)) (lo : l<a*b) (hi : a*b≤1) :
    let p := faceCubic (g^2) c
    0≤p.value l → 0≤p.value l+(1-l)*p.slope l/3 →
      0≤p.value 1-(1-l)*p.slope 1/3 → Q a b (-g) s m<0 := by
  intro p h₀ h₁ h₂
  let t := (a*b-l)/(1-l)
  have lh : 0<1-l := sub_pos.mpr (lo.trans_le hi)
  have ht : 0<t := div_pos (sub_pos.mpr lo) lh
  have ht1 : t≤1 := (div_le_one lh).mpr (by linarith)
  have nonneg := sub_nonneg.mpr ht1
  have eq : (1-t)*l+t=a*b := by dsimp [t];field_simp [lh.ne'];ring
  have B := cubic_controls p l t
  rw [eq] at B
  have h₃ : 0<p.value 1 := last_control_positive hg hg1 hc hc1 hm hm1 unit face
  have pos : 0<p.value (a*b) := by rw [B];positivity
  change 0<(faceCubic (g^2) c).value (a*b) at pos
  rw [cleared_face_cubic hg.ne' (sub_pos.mpr hc1).ne' unit face,←coord] at pos
  have bn : b≠0 := coord ▸ (mul_pos hg (sub_pos.mpr hc1)).ne'
  rw [mul_div_cancel_right₀ _ bn] at pos
  exact neg_pos.mp (pos_of_mul_pos_right pos (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
def lowerCut (r c : ℝ) :=
  let n := 1-r-4*r*c^2
  r*(1-c)*(n+2*(r*(r+4*c^2-1))*c)/n

/-- On S_V=0 the strict ratio inequality of Step 1 is exactly the lower
cut for z=ab. The two positive certificate margins follow from 0<m<1. -/
theorem second_face_lower_cut {a b g c m : ℝ} (hg : 0<g) (hg1 : g<1)
    (hc1 : c<1) (hm : 0<m) (hm1 : m<1)
    (coord : b=g*(1-c)) (face : m*(1-g^2)^2=1-g^2-4*g^2*c^2) :
    let r := g^2
    0<1-r-4*r*c^2 ∧ 0<r+4*c^2-1 ∧
    (2*(1-m)*g*c<m*(a-g) ↔ lowerCut r c<a*b) := by
  intro r
  have one : 0<1-r := by dsimp [r];nlinarith [mul_pos (sub_pos.mpr hg1) (by linarith : 0<1+g)]
  have nonzero := one.ne'
  change m*(1-r)^2=_ at face
  have identity : r*(r+4*c^2-1)=(1-r)^2-(1-r-4*r*c^2) := by ring
  have positive : 0<r*(r+4*c^2-1) := by
    rw [identity,←face];nlinarith only [mul_pos (sub_pos.mpr hm1) (sq_pos_of_pos one)]
  refine ⟨face ▸ mul_pos hm (sq_pos_of_pos one),pos_of_mul_pos_right positive (sq_nonneg g),?_⟩
  have bpos : 0<b := coord ▸ mul_pos hg (sub_pos.mpr hc1)
  have cut : m*lowerCut r c=(m*g+2*(1-m)*g*c)*b := by
    unfold lowerCut
    simp only
    rw [identity,←face,coord]
    dsimp [r] at nonzero ⊢
    field_simp [hm.ne',nonzero]
  conv_rhs => rw [←mul_lt_mul_iff_right₀ hm]
  rw [cut,show m*(a*b)=(m*a)*b by ring,mul_lt_mul_iff_left₀ bpos]
  constructor <;> intro H <;> linarith
end SE2Fold.RightFace
