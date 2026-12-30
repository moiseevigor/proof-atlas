import SE2Conjugate.SeamReflection
import SE2Conjugate.FloquetGeometry

noncomputable section
namespace JacobiConcrete
open Real Set Filter
open scoped Topology

/-- In inverse radius the reciprocal drift has zero first derivative at infinity. -/
theorem ray_drift_correction {α : ℝ} (ha : α ∈ Ioo 0 (π/2)) :
    Tendsto (fun R : ℝ => R / Floquet.length (sqrt (raySelectedModulus α R)) -
      R / Floquet.length (sin α)) atTop (𝓝 0) := by
  let s := sin α
  let c := 2 * s * cos α
  have sp : 0 < s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, pi_pos])
  have cp := cos_pos_of_mem_Ioo (show α ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos], ha.2⟩)
  have sl : s < 1 := by dsimp [s]; nlinarith [sin_sq_add_cos_sq α, sq_pos_of_pos cp, sp]
  have e := (full s sp sl).E_lt_K
  rw [full_E,full_K] at e
  have lp : 0 < Floquet.length s := mul_pos (by norm_num) (sub_pos.mpr e)
  let m := fun x : ℝ => s^2 + (c*x)^2
  have hm : HasDerivAt m 0 0 := by
    simpa [m] using ((((hasDerivAt_id (0:ℝ)).const_mul c).pow 2).const_add (s^2))
  have m0 : m 0 = s^2 := by simp [m]
  have k0 : sqrt (m 0) = s := by rw [m0, sqrt_sq sp.le]
  have hk := hm.sqrt (by rw [m0]; positivity)
  have hl := (Floquet.length_derivative (show sqrt (m 0) ∈ Ioo (0:ℝ) 1 by rw [k0]; exact ⟨sp, sl⟩)).1
  have hf := (hl.comp 0 hk).inv (by simpa [Function.comp_def,k0] using lp.ne')
  have limit := hf.tendsto_slope_zero.comp (tendsto_inv_atTop_nhdsGT_zero.mono_right
    (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ hx => ne_of_gt hx)))
  simpa [Function.comp_def, smul_eq_mul, k0, m, c, s, raySelectedModulus,
    div_eq_mul_inv, mul_sub, sqrt_sq (show 0 ≤ sin α from sp.le)] using limit

/-- The signed rotating count has bounded error about four times the limiting level. -/
theorem symmetric_far_field_count {α : ℝ} (ha : α ∈ Ioo 0 (π/2)) :
    ∀ᶠ R : ℝ in atTop, |((signedRayFiber α R).ncard : ℝ) - 4*(R/Floquet.length (sin α))| < 6 := by
  filter_upwards [eventually_gt_atTop (2*sin α), eventually_gt_atTop (2*(artanh (sin α)-sin α)),
    (ray_drift_correction ha).eventually (Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num))]
    with R hr hq h
  obtain ⟨lo,hi⟩ := ray_bounded_count_error ha hr hq
  rw [abs_lt]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩
end JacobiConcrete
