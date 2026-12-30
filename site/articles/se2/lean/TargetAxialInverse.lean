import SE2Conjugate.TargetModulus

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set

theorem axial_positive {V w a m : ℝ} (hv : 1<V) (hw : 0<w) (ha : |a|<1)
    (an : a≠0) (hm : m∈Ioo (cutoff w a) 1) : 0<axial V w a m := by
  have v : 0<V-a := by linarith [(abs_lt.mp ha).2]
  have num : 0<cutoff w a-m*a^2 := by
    linarith [(cutoff_bounds hw ha).2.2,mul_le_mul_of_nonneg_right hm.2.le (sq_nonneg a)]
  exact mul_pos (div_pos v (abs_pos.mpr an)) (sqrt_pos.mpr (div_pos num (sub_pos.mpr hm.1)))

/-- The two formulas for switching between u and m are actual inverses on
the positive longitudinal chart. -/
theorem target_axial_inverse {V w a u m : ℝ} (hv : 1<V) (hw : 0<w) (ha : |a|<1)
    (an : a≠0) (hu : 0<u) (hm : m∈Ioo (cutoff w a) 1) :
    targetModulus V w a u=m ↔ axial V w a m=u := by
  let r := cutoff w a
  have v : 0<V-a := by linarith [(abs_lt.mp ha).2]
  have den : 0<u^2+(V-a)^2 := by positivity
  have diff : 0<m-r := sub_pos.mpr hm.1
  have num : 0<r-m*a^2 := by
    change 0<cutoff w a-m*a^2
    linarith [(cutoff_bounds hw ha).2.2,mul_le_mul_of_nonneg_right hm.2.le (sq_nonneg a)]
  have G := (eq_div_iff den.ne').mp (target_modulus_gap (w:=w) hv ha an u)
  change (targetModulus V w a u-r)*(u^2+(V-a)^2)=r*(V-a)^2*(1-a^2)/a^2 at G
  have G' := (eq_div_iff (pow_ne_zero 2 an)).mp G
  rw [←sq_eq_sq₀ (axial_positive hv hw ha an hm).le hu.le]
  change _ ↔ ((V-a)/|a| *sqrt ((r-m*a^2)/(m-r)))^2=u^2
  rw [mul_pow,div_pow,sq_abs,sq_sqrt (div_pos num diff).le]
  constructor
  · intro eqn
    rw [eqn] at G'
    field_simp [an,diff.ne']
    linear_combination -G'
  · intro eqn
    field_simp [an,diff.ne'] at eqn
    apply (mul_right_injective₀ (mul_ne_zero den.ne' (pow_ne_zero 2 an)) : Function.Injective (fun x : ℝ => (u^2+(V-a)^2)*a^2*x))
    linear_combination G' + eqn

end SE2Inverse.SignedBranch
