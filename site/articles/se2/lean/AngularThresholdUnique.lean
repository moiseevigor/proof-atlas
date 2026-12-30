import SE2Conjugate.AngularThresholdLocalization
import SE2Conjugate.ThresholdHessianMinimum

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder
open scoped ContDiff

/-- Uniqueness in physical squared-modulus/amplitude coordinates, reduced
to the explicit upper, tail and off-rectangle checks, chart regularity,
and the two leading Hessian minors on the closed rational rectangle. -/
theorem threshold_unique_of_local_checks
    (upper : angularSlope 1 (sqrt certificateWitness.1) certificateWitness.2 (3/4)<705550413483143/10^15)
    (tail : 705551/1000000/(3/4-705551/1000000)<2*arcDrift (sqrt cutoffModulus) (π/2))
    (exclude : ∀ ξ ∈ Ioo (0:ℝ) 16, ∀ ζ ∈ Ioo (0:ℝ) 1, (ξ,ζ) ∉ thresholdRectangle →
      0 < boxResidual (1-16/25*exp (-ξ)) ζ (705550413483143/10^15))
    (smooth : ∀ x ∈ thresholdRectangle, ContDiffAt ℝ 2 thresholdChartSlope x)
    (minors : ∀ x ∈ thresholdRectangle, let H := fderiv ℝ (fderiv ℝ thresholdChartSlope) x
      0 < H (1,0) (1,0) ∧ 0 < H (1,0) (1,0)*H (0,1) (0,1)-(H (1,0) (0,1))^2) :
    ∃! p : ℝ × ℝ, p ∈ angularDomain (3/4) ∧
      angularSlope 1 (sqrt p.1) p.2 (3/4) = angularThreshold 1 (3/4) := by
  let β := angularThreshold 1 (3/4)
  have least := angular_threshold_least Nat.zero_lt_one (by norm_num : (0:ℝ) < 3/4)
  obtain ⟨p,hp,ep⟩ := least.1
  have lift (q : ℝ×ℝ) (hq : q ∈ angularDomain (3/4)) (eq : angularSlope 1 (sqrt q.1) q.2 (3/4)=β) :
      ∃ x ∈ thresholdRectangle, thresholdSource x=q ∧ IsMinOn thresholdChartSlope thresholdRectangle x := by
    obtain ⟨ξ,ζ,mem,chart,r⟩ := threshold_sublevel_localization tail exclude hq
      (eq.trans_lt (certificate_upper_of_witness upper)).le
    have decode := threshold_source_recovers hq chart r
    refine ⟨(ξ,ζ),mem,decode,?_⟩
    intro y hy
    change angularSlope 1 (sqrt (thresholdSource (ξ,ζ)).1) (thresholdSource (ξ,ζ)).2 (3/4) ≤ _
    rw [decode,eq]
    exact least.2.2 _ (threshold_rectangle_admissible hy)
  obtain ⟨x,hx,dx,mx⟩ := lift p hp ep
  refine ⟨p,⟨hp,ep⟩,?_⟩
  rintro q ⟨hq,eq⟩
  obtain ⟨y,hy,dy,my⟩ := lift q hq eq
  have cv : Convex ℝ thresholdRectangle := (convex_Icc ..).prod (convex_Icc ..)
  exact dy.symm.trans ((congrArg thresholdSource (threshold_hessian_minimum_unique cv smooth minors hy hx my mx)).trans dx)
end JacobiConcrete.HalfTurn
