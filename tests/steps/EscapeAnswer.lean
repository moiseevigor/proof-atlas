import AmbientAnnulus

open Real

/- A scalar witness only. No trajectory is asserted to attain this time. -/
theorem escape_bounds_separate (r R : ℝ) (hr : 0 < r) (hR : r ≤ R) :
    let B := sqrt (1 + (π/r)^2)
    let T := R + 2*π + 1
    r ≤ T ∧ T ≤ (R+4)*B + 2*π*sqrt 2 ∧ ¬ T ≤ R + 2*π := by
  have one_le (s : ℝ) (h : 1 ≤ s) : 1 ≤ sqrt s := by
    simpa using Real.sqrt_le_sqrt h
  have hB := one_le (1 + (π/r)^2) (le_add_of_nonneg_right (sq_nonneg _))
  have h2 := one_le 2 (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left hB (show 0 ≤ R + 4 by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*π by positivity)
  dsimp
  exact ⟨by linarith [Real.pi_pos], by linarith, by linarith⟩
