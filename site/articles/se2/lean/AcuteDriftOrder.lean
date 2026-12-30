import SE2Conjugate.AcuteDriftIntegral
import SE2Conjugate.ComplementDriftOrder

noncomputable section
namespace SE2Inverse.AcuteDrift
open Real Set JacobiConcrete PairOrder

def level (n : ℕ) (r m : ℝ) :=
  sqrt (m-r) * periodDrift n (sqrt m) (arcsin (sqrt (r/m)))

theorem acute_level_strictMono (n : ℕ) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (level n r) (Ioo r 1) := by
  intro m hm p hp hmp
  have M := ComplementDrift.modulus (show m∈Ioo (0:ℝ) 1 from ⟨hr.1.trans hm.1,hm.2⟩)
  have P := ComplementDrift.modulus (show p∈Ioo (0:ℝ) 1 from ⟨hr.1.trans hp.1,hp.2⟩)
  have q := arc_drift_modulus_mono M P (sqrt_le_sqrt hmp.le) (show (0:ℝ)≤π/2 by positivity)
  have qn := mul_le_mul_of_nonneg_left q (show 0≤2*(n:ℝ) by positivity)
  have period := mul_le_mul (sqrt_le_sqrt (sub_le_sub_right hmp.le r)) qn
    (mul_nonneg (by positivity) (ComplementDrift.quarter_pos M).le) (sqrt_nonneg _)
  have inc := WeightedDrift.weighted_drift_strictMono hr.1 hr.2 hm.1 hp.1 hmp
  change sqrt (m-r)*WeightedDrift.drift r m < sqrt (p-r)*WeightedDrift.drift r p at inc
  rw [acute_integral_eq hr.1 hm, acute_integral_eq hr.1 hp] at inc
  unfold level periodDrift
  rw [mul_add,mul_add]
  exact add_lt_add_of_le_of_lt period inc

theorem quarter_lower (n : ℕ) (hn : 0<n) {r m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    arcDrift (sqrt m) (π/2) ≤ periodDrift n (sqrt m) (arcsin (sqrt (r/m))) := by
  have M := ComplementDrift.modulus hm
  have h := arc_drift_angle_mono M (arcsin_nonneg.mpr (sqrt_nonneg (r/m)))
  have nonneg : 0 ≤ arcDrift (sqrt m) (arcsin (sqrt (r/m))) := by
    simpa [arcDrift,firstIntegral_zero,secondIntegral_zero] using h
  have coeff : 1 ≤ 2*(n:ℝ) := by
    have H : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold periodDrift
  linarith [mul_le_mul_of_nonneg_right coeff (ComplementDrift.quarter_pos M).le]

end SE2Inverse.AcuteDrift
