import SE2Conjugate.AngularThresholdUnique
import SE2Conjugate.AngularThresholdStationary
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder
open scoped ContDiff

/-- Only certificate inequalities remain as hypotheses; the physical
rectangle chart and its smoothness are established internally. -/
theorem threshold_unique_of_interval_checks
    (upper : angularSlope 1 (sqrt certificateWitness.1) certificateWitness.2 (3/4)<705550413483143/10^15)
    (tail : 705551/1000000/(3/4-705551/1000000)<2*arcDrift (sqrt cutoffModulus) (π/2))
    (exclude : ∀ ξ ∈ Ioo (0:ℝ) 16, ∀ ζ ∈ Ioo (0:ℝ) 1, (ξ,ζ) ∉ thresholdRectangle →
      0 < boxResidual (1-16/25*exp (-ξ)) ζ (705550413483143/10^15))
    (minors : ∀ x ∈ thresholdRectangle, let H := fderiv ℝ (fderiv ℝ thresholdChartSlope) x
      0 < H (1,0) (1,0) ∧ 0 < H (1,0) (1,0)*H (0,1) (0,1)-(H (1,0) (0,1))^2) :
    ∃! p : ℝ × ℝ, p ∈ angularDomain (3/4) ∧
      angularSlope 1 (sqrt p.1) p.2 (3/4) = angularThreshold 1 (3/4) := by
  exact threshold_unique_of_local_checks upper tail exclude
    (fun _ hx => (threshold_chart_smooth hx).of_le (by decide)) minors

/-- The nonzero tangent to a V-level kills the chart differential at a
threshold source, with strictly positive transverse slope curvature. -/
theorem threshold_kernel_curvature {x : ℝ×ℝ} (mem : x∈thresholdRectangle)
    (attains : thresholdChartSlope x=angularThreshold 1 (3/4))
    {V : ℝ×ℝ → ℝ} (dv : DifferentiableAt ℝ V x)
    (vx : fderiv ℝ V x (1,0) ≠ 0)
    (minors : let H := fderiv ℝ (fderiv ℝ thresholdChartSlope) x
      0 < H (1,0) (1,0) ∧ 0 < H (1,0) (1,0)*H (0,1) (0,1)-(H (1,0) (0,1))^2) :
    let L := fderiv ℝ V x
    let v : ℝ×ℝ := (L (0,1),-L (1,0))
    v ≠ 0 ∧ fderiv ℝ (fun y => (thresholdChartSlope y,V y)) x v = 0 ∧
      0 < fderiv ℝ (fderiv ℝ thresholdChartSlope) x v v := by
  intro L v
  have sm := threshold_chart_smooth mem
  have ne : v ≠ 0 := by intro h; exact vx (neg_eq_zero.mp (congrArg Prod.snd h))
  have split : v=L (0,1) • ((1,0):ℝ×ℝ) - L (1,0) • ((0,1):ℝ×ℝ) := by ext <;> simp [v]
  have killed : L v=0 := by rw [split,map_sub,map_smul,map_smul]; simp only [smul_eq_mul]; ring
  refine ⟨ne,?_,threshold_hessian_positive _ (sm.isSymmSndFDerivAt (by norm_num; decide) _ _) minors.1 minors.2 ne⟩
  rw [((sm.differentiableAt (by simp)).hasFDerivAt.prodMk dv.hasFDerivAt).fderiv]
  exact Prod.ext (by simp [threshold_chart_stationary mem attains]) killed
end JacobiConcrete.HalfTurn
