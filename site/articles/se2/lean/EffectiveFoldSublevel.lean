import SE2Conjugate.AngularThresholdLocalization
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- All period-one parameters at or below the cap admit coordinates strictly
inside the effective rectangle if its exterior and edges pass the residual test. -/
theorem effective_fold_sublevel
    (tail : 705551/1000000/(3/4-705551/1000000)<2*arcDrift (sqrt cutoffModulus) (π/2))
    (exclude : ∀ ξ ∈ Ioo (0:ℝ) 16, ∀ ζ ∈ Ioo (0:ℝ) 1,
      (ξ,ζ) ∉ Ioo (9.55:ℝ) 9.66 ×ˢ Ioo (0.918:ℝ) 0.921 →
      0 < boxResidual (1-16/25*exp (-ξ)) ζ (705551/1000000))
    {m a : ℝ} (mem : (m,a) ∈ angularDomain (3/4))
    (low : angularSlope 1 (sqrt m) a (3/4) ≤ 705551/1000000) :
    ∃ ξ ζ : ℝ, (ξ,ζ) ∈ Ioo (9.55:ℝ) 9.66 ×ˢ Ioo (0.918:ℝ) 0.921 ∧
      m=1-16/25*exp (-ξ) ∧ (sqrt m*sin a)^2=9/25+(m-9/25)*sin (π/2*ζ)^2 := by
  obtain ⟨ξ,ζ,pos,zm,chart,r⟩ := certificate_chart_covers mem
  refine ⟨ξ,ζ,?_,chart,r⟩
  by_contra outside
  have strict := exclude ξ ⟨pos,certificate_tail_cut mem chart low tail⟩ ζ zm outside
  rw [←chart,←certificate_box_identity mem zm r] at strict
  exact ((certificate_residual_iff mem _).mp strict).not_ge low

/-- The witness leaves enough room below the cap for the printed window width. -/
theorem effective_fold_width
    (upper : angularSlope 1 (sqrt certificateWitness.1) certificateWitness.2 (3/4)<705550413483143/10^15) :
    angularThreshold 1 (3/4) + 586516857/10^15 < 705551/1000000 := by
  linarith only [certificate_upper_of_witness upper]
end JacobiConcrete.HalfTurn
