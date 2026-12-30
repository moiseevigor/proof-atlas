import SE2Conjugate.AngularRaySource
import SE2Conjugate.AngularRadialBarrier

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.Separatrix

/-- The polar tangency slope is strictly below every positive-period
threshold. Equality would realize a rotating source on the excluded ray. -/
theorem tangentSlope_lt_periodThreshold {n : ℕ} (hn : 0<n) {w : ℝ} (hw : 0<w) :
    tangentSlope w<angularThreshold n w :=
  lt_of_not_ge (fun le => radial_contact_excludes_period n hw
    (angular_ray_source hn hw le (by norm_num) (by norm_num) (by norm_num)))
end JacobiConcrete.HalfTurn
