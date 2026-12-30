import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic

noncomputable section
namespace SE2Inverse.WeightedDrift
open Real Set
open MeasureTheory
open scoped Interval


/-- After weighting the incomplete drift, only the square-root ratio depends on m. -/
def kernel (r m t : ℝ) :=
  t^2 / sqrt (1-t^2) * sqrt ((m-r)/(m-t^2))

private theorem square_bound {r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Icc 0 (sqrt r)) : t^2 ≤ r := by
  nlinarith [sq_sqrt hr.le, mul_nonneg (sub_nonneg.mpr ht.2)
    (add_nonneg (sqrt_nonneg r) ht.1)]

theorem ratio_difference {r m n t : ℝ} (hm : r < m) (hmn : m < n)
    (ht : t^2 ≤ r) :
    (n-r)/(n-t^2) - (m-r)/(m-t^2) =
      (n-m)*(r-t^2)/((n-t^2)*(m-t^2)) := by
  have dm : 0 < m-t^2 := by linarith
  have dn : 0 < n-t^2 := by linarith
  field_simp [dm.ne',dn.ne']; ring

private theorem kernel_continuous {r m : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hm : r < m) : ContinuousOn (kernel r m) (Icc 0 (sqrt r)) := by
  intro t ht
  have ht' := square_bound hr ht
  have h₁ : 0 < 1-t^2 := by linarith
  have h₂ : 0 < m-t^2 := by linarith
  unfold kernel
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := first | exact (sqrt_pos.2 h₁).ne' | exact h₂.ne')

/-- The weighted drift is strictly increasing with r fixed. Endpoint equality
of the ratio at t = √r does not affect strictness of the integral. -/
theorem weighted_integral_increases {r m n : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hm : r < m) (hmn : m < n) :
    (∫ t in 0..sqrt r, kernel r m t) < ∫ t in 0..sqrt r, kernel r n t := by
  have hs := sqrt_pos.2 hr
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hs
    (kernel_continuous hr hr' hm) (kernel_continuous hr hr' (hm.trans hmn))
  · intro t ht
    have h := square_bound hr ⟨ht.1.le,ht.2⟩
    have e := ratio_difference hm hmn h
    have : 0 ≤ (n-m)*(r-t^2)/((n-t^2)*(m-t^2)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith))
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) (by positivity)
  · let t := sqrt r / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have h : t^2 < r := by dsimp [t]; nlinarith [sq_sqrt hr.le]
    refine ⟨t, ⟨ht.le, by dsimp [t]; linarith⟩, ?_⟩
    have e := ratio_difference hm hmn h.le
    have : 0 < (n-m)*(r-t^2)/((n-t^2)*(m-t^2)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    exact mul_lt_mul_of_pos_left (sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith))
      (by linarith)) (div_pos (sq_pos_of_pos ht) (sqrt_pos.2 (by linarith)))

def drift (r m : ℝ) :=
  ∫ t in 0..sqrt r, t^2 / (sqrt (m-t^2) * sqrt (1-t^2))

theorem weighted_integral_eq {r m : ℝ} (hm : r < m) :
    sqrt (m-r) * drift r m = ∫ t in 0..sqrt r, kernel r m t := by
  unfold drift
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  unfold kernel
  rw [Real.sqrt_div (sub_nonneg.mpr hm.le)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem weighted_drift_strictMono {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    StrictMonoOn (fun m => sqrt (m-r) * drift r m) (Ioi r) := by
  intro m hm n hn hmn
  simpa only [weighted_integral_eq hm, weighted_integral_eq hn] using
    weighted_integral_increases hr hr' hm hmn

end SE2Inverse.WeightedDrift
