import SE2Conjugate.SignedLevelModel
import SE2Conjugate.AcuteDriftSimple
import SE2Conjugate.ComplementDriftSimple

noncomputable section
namespace SE2Inverse.SignedBranch
open Set

theorem signed_scalar_rate (long : Bool) (n : ℕ) {r m : ℝ} (hr : r∈Ioo (0:ℝ) 1) (hm : m∈Ioo r 1) :
    0 < deriv (scalarLevel long n r) m :=
  match long with
  | false => AcuteDrift.acute_level_rate_positive n hr hm
  | true => ComplementDrift.complementary_level_rate_positive n hr hm

end SE2Inverse.SignedBranch
