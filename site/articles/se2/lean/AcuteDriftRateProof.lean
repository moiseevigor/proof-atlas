import SE2Conjugate.DriftRateSign
import SE2Conjugate.AcuteDriftOrder

noncomputable section
namespace SE2Inverse.AcuteDrift
open Real Set Filter Topology JacobiConcrete PairOrder WeightedDrift

/-- All positive-arc modulus roots are simple, including those below the
finite ceiling in period zero. -/
theorem acute_level_rate_positive_of_quarter (n : ℕ) {r m : ℝ} (hr : r∈Ioo (0:ℝ) 1) (hm : m∈Ioo r 1) {q : ℝ} (hq : 0<q)
    (Q : HasDerivAt (fun z => arcDrift (sqrt z) (π/2)) q m) :
    0 < deriv (level n r) m := by
  have M : m∈Ioo (0:ℝ) 1 := ⟨hr.1.trans hm.1,hm.2⟩
  have hQ : 0 < arcDrift (sqrt m) (π/2) := ComplementDrift.quarter_pos (ComplementDrift.modulus M)
  have hw := sqrt_pos.mpr (sub_pos.mpr hm.1)
  have W := ((hasDerivAt_id' m).sub_const r).sqrt (sub_pos.mpr hm.1).ne'
  have B := weighted_drift_rate hr hm.1
  have b := weighted_drift_rate_positive hr hm.1
  rw [B.deriv] at b
  have D := ((W.mul (Q.const_mul (2*(n:ℝ)))).add B)
  have eqn : level n r =ᶠ[𝓝 m] (fun z => sqrt (z-r)*(2*(n:ℝ)*arcDrift (sqrt z) (π/2))+sqrt (z-r)*drift r z) := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with z hz
    change sqrt (z-r)*(2*(n:ℝ)*arcDrift (sqrt z) (π/2)+arcDrift (sqrt z) (arcsin (sqrt (r/z)))) =
      sqrt (z-r)*(2*(n:ℝ)*arcDrift (sqrt z) (π/2))+sqrt (z-r)*drift r z
    rw [acute_integral_eq hr.1 hz,mul_add]; rfl
  rw [(D.congr_of_eventuallyEq eqn).deriv]
  change 0 < 1/(2*sqrt (m-r))*(2*(n:ℝ)*arcDrift (sqrt m) (π/2))+sqrt (m-r)*(2*(n:ℝ)*q)+_
  exact add_pos_of_nonneg_of_pos (by positivity) b

end SE2Inverse.AcuteDrift
