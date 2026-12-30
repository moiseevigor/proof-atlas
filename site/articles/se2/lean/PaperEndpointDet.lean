import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import SE2Conjugate.FirstVariation

noncomputable section
namespace JacobiConcrete.AmplitudeChart

theorem paper_source_deriv (y : V3) : HasFDerivAt paperSource (paperSourceDiff y) y := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasFDerivAt_apply 0 y
  · exact (hasFDerivAt_apply 2 y).mul (hasFDerivAt_apply 1 y)
  · exact hasFDerivAt_apply 2 y

theorem paper_source_det (y : V3) : (jacobian paperSource y).det = y 2 := by
  unfold jacobian
  rw [(paper_source_deriv y).fderiv]
  erw [Matrix.det_fin_three]
  simp [paperSourceDiff, coord]

theorem paper_jacobian_comp (σ : ℝ) (y : V3) (h0 : 0 < y 2) (h1 : y 2 < 1) : jacobian (paperEndpoint σ) y =
      jacobian (rectifiedEndpoint σ) (paperSource y) * jacobian paperSource y := by
    simp only [jacobian_eq_linearMatrix, paperEndpoint, fderiv_comp y
      (rectified_deriv σ (paperSource y) h0 h1).differentiableAt
      (paper_source_deriv y).differentiableAt, linearMatrix_comp]

/-- Pull the determinant back to (time, initial phase, modulus). The change
of phase coordinate contributes exactly one additional factor of k. -/
theorem paper_endpoint_det (σ : ℝ) (hs : σ^2 = 1) (y : V3)
    (h0 : 0 < y 2) (h1 : y 2 < 1) :
    (jacobian (paperEndpoint σ) y).det =
      (y 2)^2 / (1-(y 2)^2) * bPolynomial (inverseSource (paperSource y)) := by
  rw [paper_jacobian_comp σ y h0 h1, Matrix.det_mul, paper_source_det, rectified_det σ hs (paperSource y) h0 h1]
  change y 2 / (1-(y 2)^2) * _ * y 2 = _
  ring

/-- At every flight time and interior modulus, an endpoint-stationary
variation in manuscript coordinates exists exactly on the scalar zero set. -/
theorem paper_kernel_iff_J2 (σ : ℝ) (hs : σ^2 = 1) (y : V3)
    (h0 : 0 < y 2) (h1 : y 2 < 1) :
    (∃ v : V3, v ≠ 0 ∧ fderiv ℝ (paperEndpoint σ) y v = 0) ↔
      (full (y 2) h0 h1).J2 (y 1+y 0/(2*y 2)) (y 0/(2*y 2)) = 0 := by
  rw [nontrivial_kernel_iff, paper_jacobian_comp σ y h0 h1, Matrix.det_mul,
    paper_source_det, mul_eq_zero, or_iff_left h0.ne',
    rectified_det_J2_zero_iff σ hs (paperSource y) h0 h1]
  change ((full (y 2) h0 h1).J2 (y 2*y 1/y 2 + _) _ = 0) ↔ _
  rw [mul_div_cancel_left₀ _ h0.ne']
  rfl

/-- At each reduced zero some nonzero fixed-time variation fixes the full
endpoint to first order. This includes all modulus regimes and sheet edges. -/
theorem paper_fixed_time_kernel_iff (σ : ℝ) (hs : σ^2 = 1) (y : V3)
    (h0 : 0 < y 2) (h1 : y 2 < 1) :
    (∃ v : V3, v ≠ 0 ∧ v 0 = 0 ∧ fderiv ℝ (paperEndpoint σ) y v = 0) ↔
      (full (y 2) h0 h1).J2 (y 1+y 0/(2*y 2)) (y 0/(2*y 2)) = 0 := by
  rw [← paper_kernel_iff_J2 σ hs y h0 h1]
  constructor
  · rintro ⟨v,hv,_,hD⟩
    exact ⟨v,hv,hD⟩
  · rintro ⟨v,hv,hD⟩
    exact ⟨v,hv,paper_kernel_time σ hs y v h0 h1 hD,hD⟩

end JacobiConcrete.AmplitudeChart
