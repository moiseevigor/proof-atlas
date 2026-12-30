import SE2Conjugate.ExteriorHalf
import SE2Conjugate.AngularSourceClock

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- Subtracting the actual period count from an exterior source clock
recovers a unique acute amplitude. -/
theorem exterior_acute_clock {k A B : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hp : 0≤firstIntegral k A) :
    let T := Umbilic.geometricTarget k A B
    let p := firstIntegral k A
    let n := ⌊p/(2*K k)⌋₊
    0< |T.1.1| /|T.1.2| → |T.1.1| /|T.1.2| < |T.2| →
    ∃! a : ℝ, a∈Ioo (0:ℝ) (π/2) ∧ firstIntegral k a+2*(n:ℝ)*K k=p := by
  intro T p n pos ext
  obtain ⟨lo,hi⟩ := exterior_first_half hk hp pos ext
  let r := p-2*(n:ℝ)*K k
  let a := amplitude k hk.1 hk.2 r
  have inv : firstIntegral k a=r := integral_amplitude k hk.1 hk.2 r
  have mono := firstIntegral_strictMono k hk.1 hk.2
  change 2*(n:ℝ)*K k<p at lo
  change p<(2*(n:ℝ)+1)*K k at hi
  have ha : a∈Ioo (0:ℝ) (π/2) := by
    constructor
    · apply mono.lt_iff_lt.mp
      rw [firstIntegral_zero,inv];exact sub_pos.mpr lo
    · apply mono.lt_iff_lt.mp
      change firstIntegral k a<K k
      rw [inv];dsimp only [r];linarith only [hi]
  refine ⟨a,⟨ha,by rw [inv];exact sub_add_cancel _ _⟩,?_⟩
  intro y hy
  exact mono.injective (by rw [inv];exact eq_sub_of_add_eq hy.2)

end JacobiConcrete.HalfTurn
