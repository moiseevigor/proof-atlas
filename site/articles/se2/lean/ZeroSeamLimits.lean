import SE2Conjugate.OscillatingPositiveSeam
import SE2Conjugate.ZeroHeadingLimits

noncomputable section
namespace JacobiConcrete.Winding
open Real Set Filter Topology HalfTurn

/-- Only a bounded drift is lost by stopping at the moving amplitude:
the angular gap is at most h/w and the incomplete drift is 1/h-Lipschitz. -/
theorem zero_seam_drift_loss {k w : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hw : 0<w) :
    let a := arctan (w/sqrt (1-k^2))
    |(firstIntegral k a-secondIntegral k a)-(K k-Floquet.E k)| ≤ 1/w := by
  intro a
  let h := sqrt (1-k^2)
  have hp : 0<h := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have b := lt_tan (arctan_pos.mpr (div_pos hp hw)) (arctan_lt_pi_div_two (h/w))
  rw [tan_arctan] at b
  have inv : a=π/2-arctan (h/w) := by simpa [a,h,inv_div] using arctan_inv_of_pos (div_pos hp hw)
  have diff : |a-π/2|≤h/w := by
    rw [inv]
    rw [show π/2-arctan (h/w)-π/2 = -arctan (h/w) by ring, abs_neg, abs_of_nonneg (arctan_nonneg.mpr (div_nonneg hp.le hw.le))]
    linarith
  have loss := SE2Inverse.ZeroHeading.incomplete_drift_error hk.1 hk.2 a (π/2)
  exact loss.trans ((mul_le_mul_of_nonneg_left diff (one_div_nonneg.mpr hp.le)).trans
    (by apply le_of_eq; field_simp [hw.ne',hp.ne']))

theorem zero_seam_level_limits {w : ℝ} (hw : 0<w) :
    Tendsto (positiveSeamLevel 0 w) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (positiveSeamLevel 0 w) (𝓝[<] 1) atTop := by
  let C := sqrt (1+w^2)
  have cp : 0<C := sqrt_pos.mpr (by positivity)
  have bracket {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
      0≤positiveSeamLevel 0 w k ∧ positiveSeamLevel 0 w k≤C*H k+k := by
    let a := arctan (w/sqrt (1-k^2))
    have ap : 0≤a := arctan_nonneg.mpr (div_nonneg hw.le (sqrt_nonneg _))
    have mon : Monotone (fun A => seamDrift A k) := by
      intro A B h
      apply div_le_div_of_nonneg_right _ hk.1.le
      apply sub_nonneg.mp
      change 0 ≤ arcDisplacement k A B
      rw [arc_density hk]
      exact intervalIntegral.integral_nonneg h (fun t _ => by positivity [speed_pos k hk.1 hk.2 t])
    have bot := mon ap
    have top := mon (arctan_lt_pi_div_two (w/sqrt (1-k^2))).le
    change seamDrift a k ≤ H k at top
    have z : seamDrift 0 k=0 := by simp [seamDrift,firstIntegral_zero,secondIntegral_zero]
    change seamDrift 0 k≤seamDrift a k at bot
    rw [z] at bot
    have rad : 0<1-k^2 := by nlinarith [hk.1,hk.2]
    have lp : 0<sqrt (1-k^2+w^2) := sqrt_pos.mpr (by nlinarith [sq_nonneg w])
    have upper : k*w/sqrt (1-k^2+w^2)≤k := (div_le_iff₀ lp).mpr
      (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (by linarith)) hk.1.le)
    simp only [positiveSeamLevel,Nat.cast_zero,zero_mul,zero_add]
    exact ⟨add_nonneg (mul_nonneg cp.le bot) (div_nonneg (mul_nonneg hk.1.le hw.le) lp.le),
      add_le_add (mul_le_mul_of_nonneg_left top cp.le) upper⟩
  constructor
  · apply squeeze_zero' (g:=fun k : ℝ => C*H k+k)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with k hk using (bracket hk).1
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with k hk using (bracket hk).2
    · simpa using (radius_at_zero.const_mul C).add (nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  · apply tendsto_atTop_mono' _ (f₁:=fun k : ℝ => C*(H k-2/w))
      _ (by simpa only [sub_eq_add_neg] using ((radius_at_one.atTop_add (tendsto_const_nhds (x:=-(2/w)))).const_mul_atTop cp))
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1:ℝ)/2<1)] with k hk
    have dom : k∈Ioo (0:ℝ) 1 := ⟨by linarith [hk.1],hk.2⟩
    let a := arctan (w/sqrt (1-k^2))
    have loss := (abs_le.mp (zero_seam_drift_loss dom hw)).1
    have drift : H k-2/w≤seamDrift a k := by
      dsimp only [H,seamDrift]
      apply (le_div_iff₀ dom.1).mpr
      rw [sub_mul,div_mul_cancel₀ _ dom.1.ne']
      have bound : 1/w ≤ 2/w*k := by
        apply (div_le_div_iff_of_pos_right hw).2 (show (1:ℝ)≤2*k by linarith [hk.1]) |> fun h => by simpa [div_mul_eq_mul_div] using h
      linarith
    simp only [positiveSeamLevel,Nat.cast_zero,zero_mul,zero_add]
    exact (mul_le_mul_of_nonneg_left drift cp.le).trans (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg dom.1.le hw.le) (sqrt_nonneg _)))

end JacobiConcrete.Winding
