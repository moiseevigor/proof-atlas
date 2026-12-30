import SE2Conjugate.SignedModulusInverse

import SE2Conjugate.SignedModulusRoots
import SE2Conjugate.SignedScalarRate

noncomputable section
namespace SE2Inverse.SignedBranch
open Set

/-- A single analytic inverse on the whole open cutoff-level domain for
each period with full positive range. -/
theorem signed_analytic_inverse (long : Bool) (n : ℕ) (period : long=true ∨ 0<n) :
    ∃ g : ℝ×ℝ → ℝ, ∀ p, admissible p →
      (g p∈Ioo p.1 1 ∧ scalarLevel long n p.1 (g p)=p.2) ∧ AnalyticAt ℝ g p :=
  analytic_inverse_of_simple long n (signed_parameter_root long n period)
    (signed_scalar_rate long n)

end SE2Inverse.SignedBranch
