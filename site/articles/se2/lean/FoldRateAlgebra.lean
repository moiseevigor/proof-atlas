import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace SE2Fold
theorem scaled_amplitude_algebra (k p s c d e : ℝ) (hk : k ≠ 0) (hm : 1-k^2 ≠ 0) :
    k*(1-k^2)*((k^2*s*c-(e-(1-k^2)*p)*d)/(k*(1-k^2))-(p/k)*d) =
      k^2*s*c-e*d := by
  rw [mul_sub, mul_comm (k*(1-k^2)) (_ / _), div_mul_cancel₀ _ (mul_ne_zero hk hm)]
  have hp := div_mul_cancel₀ p hk
  linear_combination -(1-k^2)*d*hp
end SE2Fold
