import SE2Conjugate.AngularExteriorReduction
import SE2Conjugate.AngularComponentSlope
import SE2Conjugate.AngularRaySource

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- An exterior ray contains a positive-time rotating source of actual
period n precisely at or above the attained threshold, for every sign choice. -/
theorem angular_ray_iff {n : ℕ} (hn : 0<n) {w b su sv sw : ℝ} (hw : 0<w)
    (exterior : b<w) (u2 : su^2=1) (v2 : sv^2=1) (w2 : sw^2=1) :
    (∃ k : ℝ, ∃ hk : k∈Ioo (0:ℝ) 1, ∃ ψ t R : ℝ, 0<t ∧ 0<R ∧
      (core k hk.1 hk.2).periodCount t=n ∧
      (core k hk.1 hk.2).halfAngleTarget su ψ t=((su*(b*R),sv*R),sw*w)) ↔ angularThreshold n w≤b := by
  constructor
  · rintro ⟨k,hk,ψ,t,R,ht,hr,per,ray⟩
    obtain ⟨a,B,ha,coord⟩ := angular_exterior_reduction hk ht hr hw exterior u2 v2 w2 per ray
    obtain ⟨mem,idSlope⟩ := angular_component_slope hk ha n hr.ne' coord
    rw [mul_div_cancel_right₀ _ hr.ne'] at idSlope
    have low := (angular_threshold_least hn hw).2.2 (k^2,a) mem
    simpa only [Prod.fst,Prod.snd,sqrt_sq hk.1.le,←idSlope] using low
  · exact fun h => angular_ray_source hn hw h u2 v2 w2

end JacobiConcrete.HalfTurn
