import SE2Conjugate.AngularCertificateWitness
import SE2Conjugate.AngularCertificateResidual
import SE2Conjugate.AngularCertificateChart

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

def cutoffModulus := (1:ℝ)-16/25*exp (-16)

def certificateResidual (m a b : ℝ) :=
  let r := (sqrt m*sin a)^2
  let q := periodDrift 1 (sqrt m) a
  let D := sqrt (1-m+9/16*m*(1/r-1))
  let A := 5/4*sqrt (r-9/25)*sqrt (m-r)/sqrt r
  let C := 5/4*sqrt (r-9/25)*sqrt (1-r)
  q*(D-b*A)-b*C

/-- The drift check at ξ=16 excludes the entire unbounded tail. -/
theorem certificate_tail_cut {m a ξ : ℝ} (mem : (m,a)∈angularDomain (3/4))
    (chart : m=1-16/25*exp (-ξ))
    (small : angularSlope 1 (sqrt m) a (3/4)≤705551/1000000)
    (margin : 705551/1000000/(3/4-705551/1000000)<2*arcDrift (sqrt cutoffModulus) (π/2)) :
    ξ<16 := by
  by_contra! beyond
  have e : exp (-16:ℝ)<1 := exp_lt_one_iff.mpr (by norm_num)
  have cut : cutoffModulus∈Ioo (0:ℝ) 1 := by
    unfold cutoffModulus;constructor <;> linarith only [e,exp_pos (-16:ℝ)]
  have ord : cutoffModulus≤m := by
    rw [chart];unfold cutoffModulus
    linarith only [exp_le_exp.mpr (neg_le_neg beyond)]
  have kk : sqrt cutoffModulus∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr cut.1,by simpa using sqrt_lt_sqrt cut.1.le cut.2⟩
  have drift := arc_drift_modulus_mono kk (angular_domain_bounds (by norm_num) mem).1
    (sqrt_le_sqrt ord) (by linarith [pi_pos] : (0:ℝ)≤π/2)
  obtain ⟨lo,hi⟩ := angular_sublevel_drift Nat.zero_lt_one (by norm_num) (by norm_num) mem small
  norm_num only [Nat.cast_one,mul_one,Prod.fst,Prod.snd] at lo hi
  linarith only [drift,margin,lo,hi]

/-- End-to-end analytic reduction. The three numerical inputs are the
upper witness evaluation, the tail drift check, and the residual enclosure
on the bounded strip; all three remain explicit hypotheses. -/
theorem certificate_enclosure_of_checks
    (upper : angularSlope 1 (sqrt certificateWitness.1) certificateWitness.2 (3/4)<705550413483143/10^15)
    (tail : 705551/1000000/(3/4-705551/1000000)<2*arcDrift (sqrt cutoffModulus) (π/2))
    (cover : ∀ m a ξ ζ : ℝ, (m,a)∈angularDomain (3/4) → ξ∈Ioo (0:ℝ) 16 → ζ∈Ioo (0:ℝ) 1 →
      m=1-16/25*exp (-ξ) → (sqrt m*sin a)^2=9/25+(m-9/25)*sin (π/2*ζ)^2 →
      0<certificateResidual m a (70555041348314/10^14)) :
    70555041348314/10^14<angularThreshold 1 (3/4) ∧ angularThreshold 1 (3/4)<705550413483143/10^15 := by
  have up := certificate_upper_of_witness upper
  obtain ⟨⟨⟨m,a⟩,hp,eqn⟩,_,_⟩ := angular_threshold_least Nat.zero_lt_one (by norm_num : (0:ℝ)<3/4)
  obtain ⟨ξ,ζ,xlo,zm,chart,r⟩ := certificate_chart_covers hp
  have sub : angularSlope 1 (sqrt m) a (3/4)≤705551/1000000 :=
    (eqn.trans_lt up).le.trans (by norm_num)
  have xhi := certificate_tail_cut hp chart sub tail
  have positive := cover m a ξ ζ hp ⟨xlo,xhi⟩ zm chart r
  exact ⟨((certificate_residual_iff hp _).mp positive).trans_eq eqn,up⟩
end JacobiConcrete.HalfTurn
