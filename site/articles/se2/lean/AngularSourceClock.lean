import SE2Conjugate.WindingReconstruction
import SE2Conjugate.ArticleExtension

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- Adding n complete periods preserves the acute fractional part of the clock. -/
theorem angular_source_clock {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ha : A∈Ioo (0:ℝ) (π/2)) (n : ℕ) :
    let J := core k hk.1 hk.2
    let p := firstIntegral k A+2*(n:ℝ)*K k
    0<2*k*p ∧ J.periodCount (2*k*p)=n ∧
    amplitude k hk.1 hk.2 p=A+n*π ∧
    p-epsilon k hk.1 hk.2 p=2*(n:ℝ)*(K k-secondIntegral k (π/2))+(firstIntegral k A-secondIntegral k A) := by
  intro J p
  have Kp := K_pos k hk.1 hk.2
  have apos := firstIntegral_strictMono k hk.1 hk.2 ha.1
  rw [firstIntegral_zero] at apos
  have small := firstIntegral_strictMono k hk.1 hk.2 ha.2
  change firstIntegral k A<K k at small
  have pp : 0<p := add_pos_of_pos_of_nonneg apos (mul_nonneg (by positivity) Kp.le)
  have time := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hk.1) pp
  refine ⟨time,?_,?_,?_⟩
  · change ⌊(2*k*p)/(4*(k*K k))⌋₊=n
    have d := mul_pos (by norm_num : (0:ℝ)<4) (mul_pos hk.1 Kp)
    apply (Nat.floor_eq_iff (div_nonneg time.le d.le)).mpr
    constructor
    · apply (le_div_iff₀ d).mpr
      dsimp [p];nlinarith only [mul_pos hk.1 apos]
    · apply (div_lt_iff₀ d).mpr
      dsimp [p];nlinarith only [mul_lt_mul_of_pos_left small hk.1,mul_pos hk.1 Kp]
  · exact (Winding.amplitude_half_turns hk (firstIntegral k A) n).trans (by rw [amplitude_integral])
  · have H := J.epsilon_periods n (firstIntegral k A)
    change epsilon k hk.1 hk.2 p=epsilon k hk.1 hk.2 (firstIntegral k A)+2*(n:ℝ)*J.E at H
    rw [show J.E=secondIntegral k (π/2) from full_E k hk.1 hk.2] at H
    rw [H];dsimp only [epsilon,p];rw [amplitude_integral];ring
end JacobiConcrete.HalfTurn
