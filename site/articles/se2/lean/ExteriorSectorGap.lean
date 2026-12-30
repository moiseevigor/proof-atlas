import SE2Conjugate.ExteriorHalf
import SE2Conjugate.ResidualDriftSeries

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.Trial.Chart

/-- Five terms of the elliptic-gap lower series, with strictness supplied
by the next positive term. The modulus variable is m=k². -/
theorem sector_five_term_gap {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    π*m/4*(1+3*m/8+15*m^2/64+175*m^3/1024+2205*m^4/16384)<completeGap m := by
  have H := finite_drift_lower 5 hm
  change 2*π*driftSum 5 m≤4*completeGap m at H
  norm_num [driftSum,wallisWeight] at H
  nlinarith only [H,mul_pos pi_pos (pow_pos hm.1 6)]

theorem sector_large_gap {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) (lo : 4/5≤m) :
    1<completeGap m := by
  have ord := SE2Inverse.Trial.Count.drift_increasing.monotoneOn
    (show (4/5:ℝ)∈Ioo (0:ℝ) 1 by constructor <;> norm_num) hm lo
  change 4*completeGap (4/5)≤4*completeGap m at ord
  have base := sector_five_term_gap (m:=4/5) (by constructor <;> norm_num)
  linarith only [base,ord,pi_gt_d2]

/-- The denominator of the sector drift bound separates the two lower
modulus intervals from the minimum drift of a completed period. -/
theorem sector_small_drift {m q : ℝ} (hm : 9/25≤m) (hi : m≤4/5) (hq : 0≤q)
    (bound : q*(5/4*sqrt (1-m)-1/2*sqrt (m-9/25))≤1/5) : q<3*m/2 := by
  have M := sq_sqrt (show 0≤1-m by linarith)
  have N := sq_sqrt (show 0≤m-9/25 by linarith)
  by_cases low : m≤3/5
  · have d : 1/2<5/4*sqrt (1-m)-1/2*sqrt (m-9/25) := by
      have a : 3/5<sqrt (1-m) := by nlinarith [sqrt_nonneg (1-m)]
      have b : sqrt (m-9/25)<1/2 := by nlinarith
      linarith
    linarith [mul_le_mul_of_nonneg_left d.le hq]
  · have d : 2/9<5/4*sqrt (1-m)-1/2*sqrt (m-9/25) := by
      have a : 4/9<sqrt (1-m) := by nlinarith [sqrt_nonneg (1-m)]
      have b : sqrt (m-9/25)<2/3 := by nlinarith
      linarith
    by_cases zero : q=0
    · linarith
    · linarith [mul_lt_mul_of_pos_left d (lt_of_le_of_ne hq (Ne.symm zero))]
end JacobiConcrete.HalfTurn
