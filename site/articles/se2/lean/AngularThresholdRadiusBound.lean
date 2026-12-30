import SE2Conjugate.AngularThresholdRadiusSource
import SE2Conjugate.AngularThresholdLocalization
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- On every sign choice the actual period-one source selected by a global
minimizer has the certified radius. The explicit local radius enclosure is
independent of the Hessian and uniqueness checks. -/
theorem threshold_minimizer_radius_of_checks
    (upper : angularSlope 1 (sqrt certificateWitness.1) certificateWitness.2 (3/4)<705550413483143/10^15)
    (tail : 705551/1000000/(3/4-705551/1000000)<2*arcDrift (sqrt cutoffModulus) (π/2))
    (exclude : ∀ ξ ∈ Ioo (0:ℝ) 16, ∀ ζ ∈ Ioo (0:ℝ) 1, (ξ,ζ) ∉ thresholdRectangle →
      0 < boxResidual (1-16/25*exp (-ξ)) ζ (705550413483143/10^15))
    (radius : ∀ x∈thresholdRectangle, thresholdBoxRadius x∈Ioo (2689806/100000:ℝ) (2689887/100000))
    {m a : ℝ} (mem : (m,a)∈angularDomain (3/4))
    (minimum : angularSlope 1 (sqrt m) a (3/4)=angularThreshold 1 (3/4)) :
    ∃ x ∈ thresholdRectangle, thresholdSource x=(m,a) ∧
      ∀ su sv sw : ℝ, su^2=1 → sv^2=1 → sw^2=1 →
        ∃ hk : sqrt m∈Ioo (0:ℝ) 1, ∃ ψ t : ℝ, let J := core (sqrt m) hk.1 hk.2
          0<t ∧ J.periodCount t=1 ∧
          J.halfAngleTarget su ψ t=((su*(thresholdBoxTarget x).1,sv*(thresholdBoxTarget x).2),sw*(3/4)) ∧
          J.radius su ψ t∈Ioo (268980/10000:ℝ) (268989/10000) := by
  obtain ⟨ξ,ζ,hm,chart,r⟩ := threshold_sublevel_localization tail exclude mem
    (minimum.trans_lt (certificate_upper_of_witness upper)).le
  let x := (ξ,ζ)
  have decode : thresholdSource x=(m,a) := threshold_source_recovers mem chart r
  refine ⟨x,hm,decode,?_⟩
  intro su sv sw u2 v2 w2
  have source := threshold_box_physical_source hm u2 v2 w2
  change ∃ hk : sqrt (thresholdSource x).1∈Ioo (0:ℝ) 1, _ at source
  rw [decode] at source
  obtain ⟨hk,ψ,t,time,per,hit,eq⟩ := source
  refine ⟨hk,ψ,t,time,per,hit,?_⟩
  rw [eq]
  have range := radius x hm
  constructor <;> linarith only [range.1,range.2]
end JacobiConcrete.HalfTurn
