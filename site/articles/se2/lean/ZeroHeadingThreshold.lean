import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
namespace SE2Inverse.ZeroHeading
open Real

/-- Eliminate the displacement q from the two complementary endpoint coordinates. -/
theorem eliminate_displacement {h k d u v A : ℝ} (hh : 0 < h) (hk : 0 < k) (hd : 0 < d) :
    (∃ q : ℝ, u = h*q/d ∧ v = k*(sin A + q*cos A/d)) ↔
      sin A + (u/h)*cos A = v/k := by
  constructor
  · rintro ⟨q,rfl,rfl⟩
    field_simp
  · intro eqn
    refine ⟨u*d/h, by field_simp, ?_⟩
    field_simp at eqn ⊢
    linear_combination -eqn

private theorem shifted_sine (u h A : ℝ) (hh : 0 < h) :
    sqrt (u^2+h^2) * sin (A + arctan (u/h)) = h*sin A + u*cos A := by
  have pos : 0 < 1+(u/h)^2 := by positivity
  have hyp : sqrt (u^2+h^2) = h*sqrt (1+(u/h)^2) := by
    have H : u^2+h^2 = h^2*(1+(u/h)^2) := by field_simp; ring
    rw [H,sqrt_mul (sq_nonneg h),sqrt_sq hh.le]
  rw [hyp,sin_add,cos_arctan,sin_arctan]
  field_simp [(sqrt_pos.mpr pos).ne']

/-- Solvability of the scalar angular equation is exactly the quartic inequality
in the modulus. The inverse-sine witness gives the left representative. -/
theorem angular_feasibility {u v k : ℝ} (hv : 0 < v) (hk : 0 < k) (hk1 : k < 1) :
    let h := sqrt (1-k^2)
    (∃ A : ℝ, sin A + (u/h)*cos A = v/k) ↔
      k^4-(1+u^2+v^2)*k^2+v^2 ≤ 0 := by
  intro h
  have rad : 0 < 1-k^2 := by nlinarith
  have hh : 0 < h := sqrt_pos.mpr rad
  have hs : h^2 = 1-k^2 := sq_sqrt rad.le
  let r := sqrt (u^2+h^2)
  have rs : r^2 = u^2+h^2 := sq_sqrt (by positivity)
  have hr : 0 < r := sqrt_pos.mpr (by positivity)
  have equiv (A : ℝ) : sin A + (u/h)*cos A = v/k ↔
      r*sin (A+arctan (u/h))*k = v*h := by
    rw [show r*sin (A+arctan (u/h)) = _ from shifted_sine u h A hh]
    field_simp
  have squares : (v*h)^2 - (r*k)^2 = k^4-(1+u^2+v^2)*k^2+v^2 := by
    rw [mul_pow,mul_pow,rs,hs]; ring
  have bound : v*h ≤ r*k ↔ k^4-(1+u^2+v^2)*k^2+v^2 ≤ 0 := by
    rw [←squares,sub_nonpos]
    exact (sq_le_sq₀ (mul_pos hv hh).le (mul_pos hr hk).le).symm
  constructor
  · rintro ⟨A,H⟩
    apply bound.mp
    rw [←(equiv A).mp H]
    nlinarith [mul_nonneg (mul_pos hr hk).le (sub_nonneg.mpr (sin_le_one (A+arctan (u/h))))]
  · intro poly
    have den := mul_pos hr hk
    have low : 0 < v*h/(r*k) := div_pos (mul_pos hv hh) den
    have high := (div_le_one den).mpr (bound.mpr poly)
    refine ⟨arcsin (v*h/(r*k))-arctan (u/h), (equiv _).mpr ?_⟩
    rw [sub_add_cancel,sin_arcsin (by linarith) high]
    field_simp

/-- The upper zero of the quadratic in the squared modulus lies above one.
The lower zero gives the rationalized threshold in the article. -/
theorem exact_threshold {u v k : ℝ} (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) (hk1 : k < 1) :
    let h := sqrt (1-k^2)
    let z := 1+u^2+v^2
    (∃ A : ℝ, sin A + (u/h)*cos A = v/k) ↔
      2*v^2/(z+sqrt (z^2-4*v^2)) ≤ k^2 := by
  intro h z
  refine (angular_feasibility (u:=u) hv hk hk1).trans ?_
  have discriminant : z^2-4*v^2 = (z-2)^2+4*u^2 := by dsimp [z]; ring
  let D := sqrt (z^2-4*v^2)
  have ds : D^2 = z^2-4*v^2 := sq_sqrt (by rw [discriminant]; positivity)
  have dn : 0 ≤ D := sqrt_nonneg _
  have gap : |z-2| < D := by
    apply (sq_lt_sq₀ (abs_nonneg _) dn).mp
    rw [sq_abs,ds,discriminant]; nlinarith [sq_pos_of_pos hu]
  have upper : k^2 < (z+D)/2 := by
    have := neg_le_abs (z-2)
    nlinarith [mul_pos (sub_pos.mpr hk1) (show 0<1+k by linarith)]
  have sumpos : 0 < z+D := by dsimp [z]; positivity
  have lower : 2*v^2/(z+D) = (z-D)/2 := by
    apply (div_eq_iff sumpos.ne').mpr
    nlinarith [ds]
  have fac : k^4-(1+u^2+v^2)*k^2+v^2 =
      (k^2-(z-D)/2)*(k^2-(z+D)/2) := by
    change k^4-z*k^2+v^2=_
    linear_combination ds/4
  rw [lower,fac]
  constructor
  · intro nonpos
    by_contra! lowerFails
    exact (not_lt_of_ge nonpos) (mul_pos_of_neg_of_neg (sub_neg.mpr lowerFails) (sub_neg.mpr upper))
  · intro lowerHolds
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lowerHolds) (sub_nonpos.mpr upper.le)

end SE2Inverse.ZeroHeading
