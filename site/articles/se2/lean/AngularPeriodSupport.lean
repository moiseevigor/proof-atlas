import SE2Conjugate.AngularRayCriterion
import SE2Conjugate.AngularThresholdSegment
import SE2Conjugate.AngularRayPeriodPredicate

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology

/-- The first threshold is exactly the cutoff for the presence of any
positive-period source anywhere along a prescribed exterior ray. -/
theorem angular_first_period_cutoff {w b su sv sw : ℝ} (hw : 0<w) (ext : b<w)
    (u2 : su^2=1) (v2 : sv^2=1) (w2 : sw^2=1) :
    (¬ ∃ n : ℕ, 0<n ∧ rayHasPeriod n w b su sv sw) ↔ b<angularThreshold 1 w :=
  (not_congr (exists_congr (fun n => and_congr_right (fun hn =>
    angular_ray_iff (n:=n) hn hw ext u2 v2 w2)))).trans (angular_first_threshold_cutoff hw)

/-- On a fixed exterior ray the supported positive periods form a finite
initial segment. Each period has its own existential radius. -/
theorem angular_period_segment {w b su sv sw : ℝ} (hw : 0<w) (ext : b<w)
    (u2 : su^2=1) (v2 : sv^2=1) (w2 : sw^2=1) :
    ∃! N : ℕ, ∀ n : ℕ, 0<n → (rayHasPeriod n w b su sv sw ↔ n≤N) :=
  period_segment_of_criterion hw ext (fun n hn => angular_ray_iff (n:=n) hn hw ext u2 v2 w2)
end JacobiConcrete.HalfTurn
