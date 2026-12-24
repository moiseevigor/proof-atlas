import SE2Conjugate.FloquetGeometry

open Set
namespace JacobiConcrete.Floquet
open AmplitudeChart

theorem shiftAnswer (σ : ℝ) (hs : σ^2 = 1) {z : V3} (h : z 1 ∈ Ioo (0:ℝ) 1) :
    shifted 1 z 1 = z 1 ∧ path σ (shifted 1 z) 2 = path σ z 2 ∧
      path σ (shifted 1 z) ≠ path σ z := by
  have hl : 0 < length (z 1) := by
    unfold length E
    rw [← full_E (z 1) h.1 h.2]
    exact mul_pos (by norm_num) (sub_pos.mpr (full (z 1) h.1 h.2).E_lt_K)
  rw [period_translation σ h, Nat.cast_one, one_smul]
  refine ⟨by simp [shifted], by simp [drift], ?_⟩
  intro eq
  have zero : drift σ z = 0 := add_left_cancel (eq.trans (add_zero _).symm)
  have size := drift_length σ hs h
  rw [zero] at size
  simp at size
  exact hl.ne size
#print axioms shiftAnswer
end JacobiConcrete.Floquet
