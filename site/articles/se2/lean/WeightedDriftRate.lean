import SE2Conjugate.DriftRateDensity
import SE2Conjugate.WeightedDriftOrder

noncomputable section
namespace SE2Inverse.WeightedDrift
open Real Set JacobiConcrete.Seam

theorem weighted_drift_rate {r m : ℝ} (hr : r∈Ioo (0:ℝ) 1) (hm : r<m) :
    HasDerivAt (fun z => sqrt (z-r)*drift r z)
      ((1/(2*sqrt (m-r)))*(∫ t in 0..sqrt r, rateDensity r m t)) m := by
  have sr := sqrt_pos.mpr hr.1
  have sr1 : sqrt r < 1 := by simpa using sqrt_lt_sqrt hr.1.le hr.2
  have ds := short_modulus_derivative sr sr1 (by rwa [sq_sqrt hr.1.le] : (sqrt r)^2<m)
  have D := (((hasDerivAt_id' m).sub_const r).sqrt (sub_pos.mpr hm).ne').mul ds
  have id (z : ℝ) : drift r z = shortIntegral (sqrt r) z := by
    unfold drift shortIntegral shortDensity; simp only [mul_comm (sqrt (z-_))]
  simp_rw [id]
  apply D.congr_deriv
  have C (t : ℝ) (ht : t∈Icc 0 (sqrt r)) :
      ContinuousAt (shortDensity m) t ∧ ContinuousAt (slopeDensity m) t := by
    obtain ⟨_,A,B⟩ := radicands hr hm ht
    unfold shortDensity slopeDensity
    constructor
    · apply ContinuousAt.div (by fun_prop) (by fun_prop)
      exact (mul_pos B A).ne'
    · apply ContinuousAt.neg
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      exact (mul_pos (mul_pos (by norm_num) B) (pow_pos A 3)).ne'
  have L : ContinuousOn (shortDensity m) (Icc 0 (sqrt r)) := fun t ht => (C t ht).1.continuousWithinAt
  have R : ContinuousOn (slopeDensity m) (Icc 0 (sqrt r)) := fun t ht => (C t ht).2.continuousWithinAt
  change 1/(2*sqrt (m-r))*shortIntegral (sqrt r) m + sqrt (m-r)*_ = _
  unfold shortIntegral
  rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add ((L.intervalIntegrable_of_Icc sr.le).const_mul _) ((R.intervalIntegrable_of_Icc sr.le).const_mul _),
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le sr.le]
  exact fun t ht => density_identity hr hm ht

end SE2Inverse.WeightedDrift
