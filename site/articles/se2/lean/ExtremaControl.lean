import SE2Conjugate.FirstTimeAtlas

namespace AtlasExtrema
open Set

-- Traversing the same profile twice preserves its range and a period of 2K.
-- The two displayed minima differ by K, not an integer multiple of 2K.
theorem doubled (J : JacobiFull) :
    let g := fun ψ : ℝ => J.firstRoot (2*ψ)
    range g = Icc J.p0 J.p1 ∧
    (∀ ψ, g (ψ+2*J.K) = g ψ) ∧
    g (-J.p0/2) = J.p0 ∧ g (-J.p0/2+J.K) = J.p0 ∧
    ¬ ∃ n : ℤ, -J.p0/2+J.K = -J.p0/2+2*J.K*n := by
  intro g
  have step (ψ : ℝ) : g (ψ+J.K) = g ψ := by
    dsimp [g]
    rw [mul_add, J.first_root_period]
  have low : g (-J.p0/2) = J.p0 := by
    apply (J.firstRoot_lower_iff _).2
    exact ⟨0, by push_cast; ring⟩
  refine ⟨?_, ?_, low, (step _).trans low, ?_⟩
  · rw [← J.first_root_range]
    ext p
    constructor
    · rintro ⟨ψ,rfl⟩
      exact ⟨2*ψ,rfl⟩
    · rintro ⟨ψ,rfl⟩
      exact ⟨ψ/2, by dsimp [g]; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]⟩
  · intro ψ
    rw [show ψ+2*J.K = ψ+J.K+J.K by ring, step, step]
  · rintro ⟨n,h⟩
    rcases le_or_gt n 0 with hn | hn
    · have h' : (n:ℝ) ≤ 0 := by exact_mod_cast hn
      nlinarith [J.K_pos]
    · have h' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [J.K_pos]

#print axioms doubled
end AtlasExtrema
