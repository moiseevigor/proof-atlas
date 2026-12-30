import SE2Conjugate.SeparatrixSource

noncomputable section
namespace SE2Inverse.Separatrix
open Real

theorem profile_lt_time {p : ℝ} (hp : 0 < p) : profile p < p := by
  have E := add_one_lt_exp (show p+p ≠ 0 by positivity)
  rw [exp_add] at E
  have sp := sinh_pos_iff.mpr hp
  unfold profile
  apply sub_lt_iff_lt_add.mpr
  apply (div_lt_iff₀ sp).mpr
  rw [cosh_eq, sinh_eq, Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  nlinarith only [E]

theorem height_below_cone (V : ℝ) {w : ℝ} (hw : 0 < w) :
    height V w hw < w * |V| + w^2 := by
  have H := (graph_root_unique V hw).choose_spec
  have hp : 0 < parameter V w hw := H.1.1
  have B := (parameter_bounds V hw).2.2
  have upper : sqrt (V^2+w^2) ≤ |V|+w := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith only [sq_abs V,mul_nonneg (abs_nonneg V) hw.le]⟩
  have bound := (profile_lt_time hp).trans_le (B.trans upper)
  unfold height
  nlinarith only [mul_lt_mul_of_pos_left bound hw]

theorem excludes_signed_source {U V W : ℝ} (hw : W ≠ 0)
    (outside : |W| * |V| + |W|^2 ≤ |U|) : ¬ ∃ x : Source, x.reaches U V W := by
  rintro ⟨x, hit⟩
  exact ((height_below_cone V (abs_pos.mpr hw)).trans_le outside).ne
    (source_on_graph hw hit).symm

/-- The angular radius cutoff also excludes equality in the signed endpoint chart. -/
theorem ray_radius_excludes {β h R : ℝ} (angles : |β| + |h| < π / 2)
    (heading : h ≠ 0) (radius : 2 * sin h ^ 2 / cos (|β| + |h|) ≤ R) :
    ¬ ∃ x : Source, x.reaches (R * cos β / (2 * cos h))
      (-(R * sin β) / (2 * cos h)) (tan h) := by
  have B := abs_nonneg β
  have H := abs_nonneg h
  have C : 0 < cos h := cos_pos_of_mem_Ioo
    ⟨by linarith only [angles,B,neg_abs_le h],by linarith only [angles,B,le_abs_self h]⟩
  have D : 0 < cos β := cos_pos_of_mem_Ioo
    ⟨by linarith only [angles,H,neg_abs_le β],by linarith only [angles,H,le_abs_self β]⟩
  have G : 0 < cos (|β| + |h|) := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],angles⟩
  have sh : |sin h| = sin |h| := abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])
  have sb : |sin β| = sin |β| := abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])
  have hsin := Real.sin_pos_of_pos_of_lt_pi (abs_pos.mpr heading) (by linarith [Real.pi_pos] : |h| < π)
  have w : tan h ≠ 0 := by
    rw [tan_eq_sin_div_cos]
    exact div_ne_zero (abs_pos.mp (sh ▸ hsin)) C.ne'
  have r := (div_le_iff₀ G).mp radius
  have r0 := (div_nonneg (by positivity : 0 ≤ 2 * sin h ^ 2) G.le).trans radius
  apply excludes_signed_source w
  simp only [tan_eq_sin_div_cos, abs_div, abs_neg, abs_mul, abs_of_nonneg r0,
    abs_of_pos C, abs_of_pos D, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [cos_add, cos_abs, cos_abs, ←sh, ←sb] at r
  calc
    _ = (R * |sin β| * |sin h| + 2 * sin h ^ 2) / (2 * cos h ^ 2) := by
      rw [←sq_abs (sin h)]
      field_simp
    _ ≤ (R * cos β * cos h) / (2 * cos h ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [r]
    _ = _ := by field_simp

end SE2Inverse.Separatrix
