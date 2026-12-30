import SE2Conjugate.FixedCellPrefactor
import SE2Conjugate.ExteriorPeriods
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.Boundary JacobiConcrete.Seam

/-- An explicit lower bound for K−E transported from the regular endpoint
constant. It can be evaluated near modulus one without elliptic numerics. -/
theorem exterior_log_gap_lower {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    2*log 2-1+log ((1-m)⁻¹)/2-sqrt (1-m)≤completeGap m := by
  have H := (drift_endpoint_error hm).2
  rw [drift_endpoint_exact,driftRemainder] at H
  change _-(4*completeGap m+2*log (1-m))≤_ at H
  rw [log_inv];linarith

/-- The two elliptic inequalities used in the three-source certificate
follow from rational powers and logarithms. -/
theorem exterior_three_gap_thresholds :
    12<4*completeGap (4999/5000) ∧ 12<2*completeGap (99999/100000) := by
  have log₁ := strictMonoOn_log (show (2:ℝ)^12∈Ioi 0 by norm_num) (show (5000:ℝ)∈Ioi 0 by norm_num) (by norm_num)
  have log₂ := strictMonoOn_log (show (2:ℝ)^49∈Ioi 0 by norm_num) (show (100000:ℝ)^3∈Ioi 0 by norm_num) (by norm_num)
  rw [log_pow] at log₁
  rw [log_pow,log_pow] at log₂
  have h₁ := exterior_log_gap_lower (m:=4999/5000) (by constructor <;> norm_num)
  have h₂ := exterior_log_gap_lower (m:=99999/100000) (by constructor <;> norm_num)
  rw [show (1-4999/5000:ℝ)=(1/5000:ℝ) by norm_num] at h₁
  rw [show (1-99999/100000:ℝ)=(1/100000:ℝ) by norm_num] at h₂
  norm_num only [one_div,inv_inv,Nat.cast_ofNat] at h₁ h₂ log₁ log₂
  have s₁ : sqrt (5000:ℝ)⁻¹<1/50 := by nlinarith [sq_sqrt (by norm_num : 0≤(5000:ℝ)⁻¹)]
  have s₂ : sqrt (100000:ℝ)⁻¹<1/100 := by nlinarith [sq_sqrt (by norm_num : 0≤(100000:ℝ)⁻¹)]
  constructor <;> linarith [log_two_gt_d9]

/-- At the target displacement bound, the global modulus floor permits at
most one completed period and the tail floor excludes every positive period. -/
theorem exterior_three_period_exclusion {k A B : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hp : 0≤firstIntegral k A) :
    let T := Umbilic.geometricTarget k A B
    let n := ⌊firstIntegral k A/(2*K k)⌋₊
    0 < |T.2| → |T.1.1|/|T.2| <12 →
      (4999/5000≤k^2 → n≤1) ∧ (99999/100000≤k^2 → n=0) := by
  intro T n wp radius
  let q := firstIntegral k A-secondIntegral k A
  have acc := midpoint_completed_period_drift hk hp
  change 2*(n:ℝ)*(K k-E k)≤q at acc
  have kg : 0<K k-E k := sub_pos.mpr (by simpa only [full_K,full_E,E] using (full k hk.1 hk.2).E_lt_K)
  have pos := (mul_nonneg (by positivity : 0≤2*(n:ℝ)) kg.le).trans acc
  have comp := (exterior_component_bounds (A:=A) (B:=B) hk pos).1
  have cap := (div_lt_iff₀ wp).mp radius
  change |T.2| *q ≤ |T.1.1| at comp
  have below : q<12 := by by_contra! h;nlinarith [mul_le_mul_of_nonneg_left h wp.le]
  have ord {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) (le : m≤k^2) : completeGap m≤K k-E k := by
    have H := SE2Inverse.Trial.Count.drift_increasing.monotoneOn hm (show k^2∈Ioo (0:ℝ) 1 from ⟨sq_pos_of_pos hk.1,by nlinarith [hk.1,hk.2]⟩) le
    change 4*completeGap m≤4*(K (sqrt (k^2))-E (sqrt (k^2))) at H
    rw [sqrt_sq hk.1.le] at H;linarith
  obtain ⟨g₁,g₂⟩ := exterior_three_gap_thresholds
  constructor
  · intro hm
    by_contra! nh
    have two : (2:ℝ)≤n := by exact_mod_cast nh
    linarith [ord (by constructor <;> norm_num) hm,mul_le_mul_of_nonneg_right two kg.le]
  · intro hm
    by_contra nh
    have one : (1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nh
    linarith [ord (by constructor <;> norm_num) hm,mul_le_mul_of_nonneg_right one kg.le]
end JacobiConcrete.HalfTurn
