import SE2Conjugate.ShortIntegral
import SE2Conjugate.WeightedDriftOrder

noncomputable section
namespace SE2Inverse.AcuteDrift
open Real Set JacobiConcrete

/-- Identify the transformed drift with the original incomplete elliptic difference. -/
theorem acute_integral_eq {r m : ℝ} (hr : 0 < r) (hm : m ∈ Ioo r 1) :
    WeightedDrift.drift r m = firstIntegral (sqrt m) (arcsin (sqrt (r/m))) -
      secondIntegral (sqrt m) (arcsin (sqrt (r/m))) := by
  have mp := hr.trans hm.1
  have M : sqrt m ∈ Ioo (0:ℝ) 1 :=
    ⟨sqrt_pos.mpr mp, by simpa using sqrt_lt_sqrt mp.le hm.2⟩
  have bound : |sqrt r| < sqrt m := by rw [abs_of_nonneg (sqrt_nonneg r)]; exact sqrt_lt_sqrt hr.le hm.1
  have h := Seam.short_eq_difference M bound
  change Seam.shortIntegral (sqrt r) ((sqrt m)^2) = firstIntegral _ _ -
    secondIntegral _ (amplitude _ _ _ (firstIntegral _ _)) at h
  rw [sq_sqrt mp.le, amplitude_integral] at h
  rw [sqrt_div hr.le]
  convert h using 1
  unfold WeightedDrift.drift Seam.shortIntegral Seam.shortDensity
  simp only [mul_comm (sqrt (m-_))]

end SE2Inverse.AcuteDrift
