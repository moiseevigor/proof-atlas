import SE2Conjugate.OscillatingHamiltonian

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- At fixed oscillating momentum the real lifted heading determines the clock. -/
theorem oscillating_heading_clock {k σ : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hs : σ^2 = 1) (ψ T θ : ℝ) :
    oscillatingFlow hk σ ψ T 2 = θ ↔
      T = firstIntegral k (amplitude k hk.1 hk.2 ψ - σ*θ) - ψ := by
  let A := amplitude k hk.1 hk.2
  change σ*(A ψ-A (ψ+T)) = θ ↔ _
  have inverse := integral_amplitude k hk.1 hk.2 (ψ+T)
  constructor
  · intro h
    have e : A ψ - σ*θ = A (ψ+T) := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith
    rw [e]; linarith
  · intro h
    have e : firstIntegral k (A ψ-σ*θ) = firstIntegral k (A (ψ+T)) := by
      change firstIntegral k (A (ψ+T)) = ψ+T at inverse
      linarith
    have eq := (firstIntegral_strictMono k hk.1 hk.2).injective e
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith

/-- A nonzero principal heading fixes the orientation and lies in the first
open half-period. Uniqueness here is for a fixed modulus and initial phase. -/
theorem oscillating_principal_clock {k σ θ : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hs : σ^2 = 1) (angle : |θ| < π) (ψ T : ℝ) :
    (0 < T ∧ oscillatingFlow hk σ ψ T 2 = θ) ↔
      (σ*θ < 0 ∧ T ∈ Ioo 0 (2*K k) ∧
        T = firstIntegral k (amplitude k hk.1 hk.2 ψ - σ*θ) - ψ) := by
  let A := amplitude k hk.1 hk.2
  have mono := amplitude_strictMono k hk.1 hk.2
  have shift : A (ψ+2*K k) = A ψ + π := by
    simpa [A] using amplitude_half_turns hk ψ 1
  constructor
  · rintro ⟨pos, heading⟩
    have clock := (oscillating_heading_clock hk hs ψ T θ).mp heading
    change σ*(A ψ-A (ψ+T)) = θ at heading
    have inc : A ψ < A (ψ+T) := mono (by linarith)
    have diff : σ*θ = A ψ-A (ψ+T) := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith
    have bound : -(σ*θ) < π := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> rcases abs_lt.mp angle with ⟨_,_⟩ <;> linarith
    have less : A (ψ+T) < A (ψ+2*K k) := by rw [shift]; linarith
    exact ⟨by linarith, ⟨pos, by linarith [mono.lt_iff_lt.mp less]⟩, clock⟩
  · rintro ⟨_, cell, clock⟩
    exact ⟨cell.1, (oscillating_heading_clock hk hs ψ T θ).mpr clock⟩

/-- Each compatible orientation reaches the prescribed principal heading exactly
once for fixed modulus and phase. The spatial target is not prescribed here. -/
theorem oscillating_principal_time_unique {k σ θ : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hs : σ^2 = 1) (angle : |θ| < π) (orient : σ*θ < 0) (ψ : ℝ) :
    ∃! T, T ∈ Ioo 0 (2*K k) ∧ oscillatingFlow hk σ ψ T 2 = θ := by
  let A := amplitude k hk.1 hk.2
  let T := firstIntegral k (A ψ-σ*θ)-ψ
  have inc := (firstIntegral_strictMono k hk.1 hk.2)
    (show A ψ < A ψ-σ*θ by linarith)
  have init : firstIntegral k (A ψ) = ψ := integral_amplitude k hk.1 hk.2 ψ
  have pos : 0 < T := by dsimp [T]; linarith
  have hit := (oscillating_heading_clock hk hs ψ T θ).mpr rfl
  have cell := ((oscillating_principal_clock hk hs angle ψ T).mp ⟨pos, hit⟩).2.1
  exact ⟨T, ⟨cell, hit⟩, fun t ht => (oscillating_heading_clock hk hs ψ t θ).mp ht.2⟩

end JacobiConcrete.Winding
