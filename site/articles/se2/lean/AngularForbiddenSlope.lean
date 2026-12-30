import SE2Conjugate.AngularRayPeriodPredicate
import SE2Conjugate.AngularRayCriterion
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set
theorem angular_forbidden_slope {w su sv sw : ℝ} {n : ℕ} (hn : 0<n)
    (hw : 0<w) (u2 : su^2=1) (v2 : sv^2=1) (w2 : sw^2=1) :
    ∀ b<angularThreshold n w, ¬rayHasPeriod n w b su sv sw :=
  fun _ before source => before.not_ge ((angular_ray_iff hn hw
    (before.trans (angular_threshold_least hn hw).2.1) u2 v2 w2).mp source)
end JacobiConcrete.HalfTurn
