import SE2Conjugate.CellCount
import SE2Conjugate.Construction

noncomputable section
namespace JacobiConcrete.ProjectionPhase
open Real Set

/-- The actual reduced Jacobian in midpoint-amplitude coordinates. -/
def constraint (k : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) (A B : ℝ) : ℝ :=
  (full k hk.1 hk.2).J2 (firstIntegral k B) (firstIntegral k A)

theorem constraint_eq (k : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) (A B : ℝ) :
    let J := (full k hk.1 hk.2).toJacobiData
    let p := firstIntegral k A
    constraint k hk A B = J.α p * sin B ^ 2 + J.β p * cos B ^ 2 := by
  intro J p
  change _ * sin (amplitude k _ _ (firstIntegral k B)) ^ 2 +
    _ * cos (amplitude k _ _ (firstIntegral k B)) ^ 2 = _
  rw [amplitude_integral]

theorem physical_phase_partial (k : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) (A B : ℝ)
    (hp : firstIntegral k A ∈ Icc (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1)
    (hb : B ∈ Ioo (0:ℝ) (π/2)) :
    let J := (full k hk.1 hk.2).toJacobiData
    let p := firstIntegral k A
    let rate := 2 * sin B * cos B * (J.α p - J.β p)
    HasDerivAt (constraint k hk A) rate B ∧ 0 < rate := by
  intro J p rate
  let cell := (full k hk.1 hk.2).leftBracket 0
  have hc : p ∈ Icc cell.p0 cell.p1 := hp
  have gap : 0 < J.α p - J.β p := by
    change 0 < cell.toJacobiData.α p - cell.toJacobiData.β p
    rw [cell.alpha_sub_beta hc]
    exact mul_pos (cell.ell_pos_Icc hc) (cell.Dz_pos_Icc hc)
  have f := funext (constraint_eq k hk A)
  rw [f]
  constructor
  · apply ((((hasDerivAt_sin B).pow 2).const_mul (J.α p)).add
        (((hasDerivAt_cos B).pow 2).const_mul (J.β p))).congr_deriv
    dsimp only [rate]
    simp
    ring
  · have hs := sin_pos_of_pos_of_lt_pi hb.1 (by linarith only [show B < π/2 from hb.2, Real.pi_pos] : B < π)
    have hc := cos_pos_of_mem_Ioo (show B ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [hb.1,Real.pi_pos],hb.2⟩)
    exact mul_pos (mul_pos (mul_pos (by norm_num) hs) hc) gap

theorem fundamental_phase (k : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) (A : ℝ)
    (hp : firstIntegral k A ∈ Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1) :
    let cell := (full k hk.1 hk.2).leftBracket 0
    let r := cell.r (firstIntegral k A)
    let angle := arcsin (sqrt r)
    angle ∈ Ioo (0:ℝ) (π/2) ∧ constraint k hk A angle = 0 ∧
      ∀ B ∈ Ioo (0:ℝ) (π/2), constraint k hk A B = 0 → B = angle := by
  intro cell r angle
  have hr : 0 < r := cell.r_pos hp
  have hr1 : r < 1 := cell.r_lt_one hp
  have hroot := Real.sq_sqrt hr.le
  have hs := Real.sqrt_pos.2 hr
  have hs1 : sqrt r < 1 := by nlinarith
  have test (B : ℝ) : constraint k hk A B = 0 ↔ sin B ^ 2 = r := by
    have H := cell.J2_eq_zero_iff (Ioo_subset_Icc_self hp) (firstIntegral k B)
    change constraint k hk A B = 0 ↔ sin (amplitude k _ _ (firstIntegral k B)) ^ 2 = r at H
    simpa only [amplitude_integral] using H
  refine ⟨⟨arcsin_pos.mpr hs, arcsin_lt_pi_div_two.mpr hs1⟩, (test angle).2 ?_, ?_⟩
  · rw [show angle = arcsin (sqrt r) from rfl, sin_arcsin (by linarith) hs1.le]
    exact hroot
  · intro B hb hz
    have eq := (test B).1 hz
    have pos := sin_pos_of_pos_of_lt_pi hb.1 (by linarith only [show B < π/2 from hb.2, Real.pi_pos] : B < π)
    have same : sin B = sqrt r := by nlinarith
    change B = arcsin (sqrt r)
    rw [← same, arcsin_sin (by linarith [hb.1, Real.pi_pos]) hb.2.le]

end JacobiConcrete.ProjectionPhase
