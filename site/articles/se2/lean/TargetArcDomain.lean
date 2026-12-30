import SE2Conjugate.TargetModulus

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set

/-- Both original arc inequalities reduce to a single unsquared sign test. -/
theorem target_modulus_domain {V w a u : ℝ} (hv : 1<V) (hw : 0<w)
    (ha : |a|<1) (an : a≠0) (hu : 0<u) :
    targetModulus V w a u ∈ Ioo (cutoff w a) 1 ↔ w*(V-a)<u*|a| := by
  let m := targetModulus V w a u
  have v : 0<V-a := by linarith [(abs_lt.mp ha).2]
  have den : 0<u^2+(V-a)^2 := by positivity
  have A := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one a).mpr ha)
  have W : 0<1+w^2 := by positivity
  have G := target_modulus_gap (w:=w) hv ha an u
  have low : cutoff w a < m := by
    exact sub_pos.mp (G.trans_gt (div_pos (gap_factor_positive hv hw ha an) den))
  have eqn : (1-m)*((1+w^2)*a^2*(u^2+(V-a)^2)) =
      (1-a^2)*((u*|a|)^2-(w*(V-a))^2) := by
    have e := (eq_div_iff den.ne').mp G
    unfold gapFactor cutoff at e
    dsimp [m]
    simp only [mul_pow,sq_abs]
    field_simp [W.ne',an] at e
    linear_combination -e
  have factor : 0<(1+w^2)*a^2*(u^2+(V-a)^2) := by positivity
  constructor
  · intro h
    have s := mul_pos (sub_pos.mpr h.2) factor
    rw [eqn] at s
    have t := pos_of_mul_pos_right s A.le
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (sub_pos.mp t)
  · intro h
    have t := pow_lt_pow_left₀ h (by positivity) (by decide : 2≠0)
    have s := mul_pos A (sub_pos.mpr t)
    rw [←eqn] at s
    exact ⟨low,sub_pos.mp (pos_of_mul_pos_left s factor.le)⟩

end SE2Inverse.SignedBranch
