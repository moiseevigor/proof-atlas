import SE2Conjugate.Modulus

noncomputable section
namespace JacobiConcrete.RightCell

/-- The constant D in Step 1, expressed in the modulus k rather than m=k². -/
def drift (k : ℝ) :=
  (2-k^2)*secondIntegral k (Real.pi/2)-2*(1-k^2)*K k

theorem drift_derivative {k : ℝ} (hk : 0<k) (hk1 : k<1) :
    HasDerivAt drift (3*k*(K k-secondIntegral k (Real.pi/2))) k := by
  have sq := (hasDerivAt_id' k).pow 2
  have H := (((sq.const_sub 2).mul (hasDerivAt_completeSecond k hk hk1))).sub
    (((sq.const_sub 1).const_mul 2).mul (hasDerivAt_K k hk hk1))
  apply H.congr_deriv
  have den : 1-k^2 ≠ 0 := by nlinarith
  simp only [Pi.pow_apply]
  field_simp [hk.ne',den]
  ring

open Set Filter MeasureTheory
open scoped Topology

private theorem K_continuous_zero : ContinuousAt K 0 := by
  let f (z : ℝ × ℝ) := 1 / max (1/2 : ℝ) (speed z.1 z.2)
  have cf : Continuous f := continuous_const.div (continuous_const.max speed_joint_continuous)
    (fun z => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)))
  have F := intervalIntegral.continuous_parametric_primitive_of_continuous (f := fun k t => f (k,t)) (μ := volume) (a₀ := (0:ℝ)) cf
  have C := F.comp (continuous_id.prodMk (continuous_const (y := Real.pi/2)))
  apply C.continuousAt.congr
  filter_upwards [Ioo_mem_nhds (by norm_num : -(1/2:ℝ)<0) (by norm_num : (0:ℝ)<1/2)] with k hk
  apply intervalIntegral.integral_congr
  intro t _
  have small : k^2 ≤ 1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk.2.le) (sub_nonneg.mpr hk.1.le)]
  have rad : (1/2:ℝ)^2 ≤ 1-k^2*Real.sin t^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_sq_le_one t) (sq_nonneg k)]
  have lower : (1/2:ℝ) ≤ speed k t := (Real.le_sqrt (by norm_num) (by linarith)).mpr rad
  change 1 / max (1/2 : ℝ) (speed k t) = 1 / speed k t
  rw [max_eq_right lower]

theorem drift_positive {k : ℝ} (hk : 0<k) (hk1 : k<1) : 0<drift k := by
  have E := secondIntegral_joint_continuous.comp (continuous_id.prodMk (continuous_const (y:=Real.pi/2)))
  have cont : ContinuousAt drift 0 := by
    unfold drift
    exact ((continuousAt_const.sub (continuousAt_id.pow 2)).mul E.continuousAt).sub
      ((continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))).mul K_continuous_zero)
  have mono : StrictMonoOn drift (Ico (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    · intro x hx
      rcases eq_or_lt_of_le hx.1 with h | h
      · subst x; exact cont.continuousWithinAt
      · exact (drift_derivative h hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(drift_derivative hx.1 hx.2).deriv]
      have gap := (full x hx.1 hx.2).E_lt_K
      rw [full_E,full_K] at gap
      exact mul_pos (mul_pos (by norm_num) hx.1) (sub_pos.mpr gap)
  have H := mono (by constructor <;> norm_num : (0:ℝ) ∈ Ico 0 1) ⟨hk.le,hk1⟩ hk
  simpa [drift,K,firstIntegral,secondIntegral,weight,speed] using H

end JacobiConcrete.RightCell
