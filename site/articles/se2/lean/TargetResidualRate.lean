import SE2Conjugate.TargetResidualChain
import SE2Conjugate.SignedScalarRate
import SE2Conjugate.TargetArcDomain

noncomputable section
namespace SE2Inverse.SignedBranch
open Set

theorem signed_target_rates (long : Bool) (n : ℕ) {V w a u : ℝ}
    (hv : 1<V) (hw : 0<w) (ha : |a|<1) (an : a≠0) (hu : 0<u)
    (inside : w*(V-a)<u*|a|) :
    0 < deriv (weightedResidual long n V w a) u ∧
      (targetResidual long n V w a u=0 → 0 < deriv (targetResidual long n V w a) u) := by
  have hm := (target_modulus_domain hv hw ha an hu).mpr inside
  have hr := cutoff_bounds hw ha
  exact target_rates_of_modulus_rate long n hv hw ha an hu hm
    (signed_scalar_rate long n ⟨hr.1,hr.2.1⟩ hm)

end SE2Inverse.SignedBranch
