import SE2Conjugate.TargetModulus

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set PairOrder

theorem weighted_required_drift {V w a : ℝ} (hv : 1<V) (hw : 0<w)
    (ha : |a|<1) (an : a≠0) (u : ℝ) :
    sqrt (targetModulus V w a u-cutoff w a)*targetDrift u V w a = required V w a := by
  have v : 0<V-a := by linarith [(abs_lt.mp ha).2]
  have den : 0<u^2+(V-a)^2 := by positivity
  have W : 0<1+w^2 := by positivity
  obtain ⟨rp,ro,_⟩ := cutoff_bounds hw ha
  have G := target_modulus_gap (w:=w) hv ha an u
  have low := G.trans_gt (div_pos (gap_factor_positive hv hw ha an) den)
  have comp : 1-cutoff w a=(1-a^2)/(1+w^2) := by
    unfold cutoff; field_simp [W.ne']; ring
  have lhs : 0 ≤ sqrt (targetModulus V w a u-cutoff w a)*targetDrift u V w a := by
    unfold targetDrift; positivity
  have rhs := (branch_inputs hw hv ha an).1
  apply (sq_eq_sq₀ lhs rhs.le).mp
  unfold targetDrift required
  rw [mul_pow,mul_pow,div_pow,div_pow,sq_sqrt low.le,sq_sqrt den.le,sq_sqrt W.le,
    sq_sqrt (mul_nonneg rp.le (sub_nonneg.mpr ro.le)),sq_abs,G,comp]
  unfold gapFactor
  field_simp [an,den.ne',W.ne']

end SE2Inverse.SignedBranch
