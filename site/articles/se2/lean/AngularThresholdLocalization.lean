import SE2Conjugate.AngularCertificateBox
import SE2Conjugate.AngularThresholdRectangle

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- At the upper comparison level the external exclusion test controls the
entire physical sublevel, including its boundary. Retained boxes require
no residual estimate. -/
theorem threshold_sublevel_localization
    (tail : 705551/1000000/(3/4-705551/1000000)<2*arcDrift (sqrt cutoffModulus) (π/2))
    (exclude : ∀ ξ ∈ Ioo (0:ℝ) 16, ∀ ζ ∈ Ioo (0:ℝ) 1, (ξ,ζ) ∉ thresholdRectangle →
      0 < boxResidual (1-16/25*exp (-ξ)) ζ (705550413483143/10^15))
    {m a : ℝ} (mem : (m,a) ∈ angularDomain (3/4))
    (low : angularSlope 1 (sqrt m) a (3/4) ≤ 705550413483143/10^15) :
    ∃ ξ ζ : ℝ, (ξ,ζ) ∈ thresholdRectangle ∧ m=1-16/25*exp (-ξ) ∧
      (sqrt m*sin a)^2=9/25+(m-9/25)*sin (π/2*ζ)^2 := by
  obtain ⟨ξ,ζ,pos,zm,chart,r⟩ := certificate_chart_covers mem
  have cap := certificate_tail_cut mem chart (low.trans (by norm_num)) tail
  refine ⟨ξ,ζ,?_,chart,r⟩
  by_contra outside
  have strict := exclude ξ ⟨pos,cap⟩ ζ zm outside
  rw [←chart,←certificate_box_identity mem zm r] at strict
  exact ((certificate_residual_iff mem _).mp strict).not_ge low

/-- A positive gap between the first and second period thresholds excludes
all higher periods at the first threshold and throughout a right neighborhood. -/
theorem threshold_window_higher_periods {w : ℝ} (hw : 0 < w) :
    ∃ δ > 0, ∀ b : ℝ, b < angularThreshold 1 w + δ →
      ∀ n : ℕ, 2 ≤ n → ∀ p ∈ angularDomain w, b < angularSlope n (sqrt p.1) p.2 w := by
  have gap := angular_threshold_strict_order hw Nat.zero_lt_one (by decide : 1 < 2)
  refine ⟨angularThreshold 2 w-angularThreshold 1 w,sub_pos.mpr gap,?_⟩
  intro b low n hn p mem
  have threshold : b < angularThreshold 2 w := by linarith
  have first := (angular_threshold_least (by decide : 0<2) hw).2.2 p mem
  rcases eq_or_lt_of_le hn with eq | lt
  · subst n; exact threshold.trans_le first
  · exact (threshold.trans_le first).trans (angular_period_order hw mem lt)

end JacobiConcrete.HalfTurn
