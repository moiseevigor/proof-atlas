import SE2Conjugate.AngularForbiddenSlope
import SE2Conjugate.AngularThresholdJacobian

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set AmplitudeChart

/-- Every actual threshold source is singular in the original rotating
endpoint coordinates. The concrete midpoint determinant vanishes there. -/
theorem angular_threshold_conjugate {n : ℕ} (hn : 0<n) {k ψ t R w su sv sw : ℝ}
    (hk : k∈Ioo (0:ℝ) 1) (ht : 0<t) (hr : 0<R) (hw : 0<w)
    (u2 : su^2=1) (v2 : sv^2=1) (w2 : sw^2=1)
    (per : (core k hk.1 hk.2).periodCount t=n)
    (ray : (core k hk.1 hk.2).halfAngleTarget su ψ t=((su*(angularThreshold n w*R),sv*R),sw*w)) :
    (jacobian (rectifiedEndpoint su) ![t,k*ψ,k]).det=0 ∧
    (full k hk.1 hk.2).J2 (ψ+t/(2*k)) (t/(2*k))=0 :=
  source_jacobian_of_forbidden hk ht hr hw u2 w2 per ray (angular_forbidden_slope hn hw u2 v2 w2)
end JacobiConcrete.HalfTurn
