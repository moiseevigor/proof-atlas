import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- A scalar family on [0,1]. It models cardinality alone, not the article's map.
   In Lean the reciprocal of zero is zero. -/
theorem singleton_missing_bound :
    let F : ℝ → Set ℝ := fun x => {x⁻¹}
    IsCompact (Set.Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∃! y, y ∈ F x) ∧
    ∀ M : ℝ, ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ F x, M < y := by
  refine ⟨isCompact_Icc, fun x _ => ⟨x⁻¹, rfl, fun _ h => h⟩, ?_⟩
  intro M
  have h : 1 ≤ |M| + 1 := by linarith [abs_nonneg M]
  refine ⟨(|M| + 1)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ h⟩, _, rfl, ?_⟩
  rw [inv_inv]
  linarith [le_abs_self M]
