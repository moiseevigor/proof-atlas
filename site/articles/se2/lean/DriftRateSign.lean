import SE2Conjugate.WeightedDriftRate

noncomputable section
namespace SE2Inverse.WeightedDrift
open Real Set JacobiConcrete.Seam

theorem weighted_drift_rate_positive {r m : ℝ} (hr : r∈Ioo (0:ℝ) 1) (hm : r<m) :
    0 < deriv (fun z => sqrt (z-r)*drift r z) m := by
  rw [(weighted_drift_rate hr hm).deriv]
  apply mul_pos (by have := sqrt_pos.mpr (sub_pos.mpr hm); positivity)
  have sr := sqrt_pos.mpr hr.1
  apply intervalIntegral.integral_pos sr
  · intro t ht
    obtain ⟨_,A,B⟩ := radicands hr hm ht
    unfold rateDensity
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact (mul_pos (pow_pos A 3) B).ne'
  · intro t ht
    have H := (radicands hr hm ⟨ht.1.le,ht.2⟩).1
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr H)) (by positivity)
  · let t := sqrt r/2
    have ht : 0<t := by unfold t; positivity
    have h : t^2<r := by unfold t; nlinarith [sq_sqrt hr.1.le]
    have mem : t∈Icc 0 (sqrt r) := ⟨ht.le,by unfold t; linarith⟩
    obtain ⟨_,A,B⟩ := radicands hr hm mem
    exact ⟨t,mem,div_pos (mul_pos (sq_pos_of_pos ht) (sub_pos.mpr h)) (mul_pos (pow_pos A _) B)⟩

end SE2Inverse.WeightedDrift
