import AtlasClockSpeed

open Set AtlasAction AtlasClockSpeed

theorem clockAnswer (v : V) (hv : ‖v‖ = 1) :
    LipschitzOnWith 1 (fun t : ℝ => t) (Icc 0 1) ∧
    LipschitzOnWith 1 (fun t : ℝ => t • v) (Icc 0 1) ∧
    ¬ Joint 1 (fun t => t) (fun t => t • v) := by
  refine ⟨LipschitzWith.id.lipschitzOnWith, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    simp [dist_eq_norm, ← sub_smul, norm_smul, hv]
  · intro h
    have bad := h 0 (by simp) 1 (by simp)
    norm_num [hv] at bad
#print axioms clockAnswer
