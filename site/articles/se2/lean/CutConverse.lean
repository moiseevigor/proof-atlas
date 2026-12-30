import SE2Conjugate.FirstTimeAtlas

namespace AtlasCut
open JacobiConcrete JacobiConcrete.FirstRoot

/-- A single candidate c is fixed across all real phase lifts.
This characterizes a number. It does not identify a geometric cut time. -/
theorem comparison_iff (σ : ℝ) (hσ : σ^2 = 1) (k : Modulus) (c : ℝ) :
    let J := full k.1 k.2.1 k.2.2
    (∀ ψ : ℝ, ∃ t, IsLeast (stationaryTimes σ k ψ) t ∧ c ≤ t ∧
      (t = c ↔ ∃ n : ℤ, ψ = -J.p0 + 2*J.K*n)) ↔ c = 2*(k:ℝ)*J.p0 := by
  intro J
  constructor
  · intro h
    obtain ⟨t, least, _, eq⟩ := h (-J.p0)
    have ht : t = c := eq.mpr ⟨0, by simp⟩
    have same := least.unique (least_stationary_time σ hσ k (-J.p0))
    have corner := (physical_extreme_phases k (-J.p0)).1.mpr ⟨0, by simp [J]⟩
    exact ht.symm.trans (same.trans corner)
  · intro formula ψ
    exact conditional_cut_comparison σ hσ k ψ c formula

/-- Half the proposed number is positive and strictly below every least time. -/
theorem smaller_bound (σ : ℝ) (hσ : σ^2 = 1) (k : Modulus) :
    let J := full k.1 k.2.1 k.2.2
    let c := (k:ℝ)*J.p0
    0 < c ∧ c ≠ 2*(k:ℝ)*J.p0 ∧
      ∀ ψ : ℝ, ∃ t, IsLeast (stationaryTimes σ k ψ) t ∧ c < t := by
  intro J c
  have pos : 0 < c := mul_pos k.2.1 J.p0_pos
  have lt : c < 2*(k:ℝ)*J.p0 := by rw [mul_assoc]; exact lt_two_mul_self pos
  refine ⟨pos, lt.ne, fun ψ => ⟨_, least_stationary_time σ hσ k ψ, lt.trans_le ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (J.firstRoot_spec ψ).1.1 (by linarith [k.2.1])

#print axioms comparison_iff
#print axioms smaller_bound
end AtlasCut
