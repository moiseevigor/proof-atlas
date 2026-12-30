import SE2Conjugate.ZeroHeadingReconstruction

noncomputable section
namespace SE2Inverse.ZeroHeading
open Real

/-- The rationalized lower root lies strictly between zero and one and
satisfies its defining quadratic for every off-axis target. -/
theorem threshold_quadratic {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    let r := thresholdSquared u v
    0 < r ∧ r < 1 ∧ r^2 - (1+u^2+v^2)*r + v^2 = 0 := by
  let z := 1+u^2+v^2
  let D := sqrt (z^2-4*v^2)
  have disc : z^2-4*v^2 = (z-2)^2+4*u^2 := by dsimp [z]; ring
  have ds : D^2 = z^2-4*v^2 := sq_sqrt (by rw [disc]; positivity)
  have gap : |z-2| < D := by
    apply (sq_lt_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
    rw [sq_abs,ds,disc]
    nlinarith [sq_pos_of_pos hu]
  have den : 0 < z+D := by dsimp [z,D]; positivity
  have root : thresholdSquared u v = (z-D)/2 := by
    apply (div_eq_iff den.ne').mpr
    nlinarith [ds]
  refine ⟨div_pos (by positivity) den, ?_, ?_⟩
  · rw [root]; linarith [le_abs_self (z-2)]
  · change (thresholdSquared u v)^2-z*thresholdSquared u v+v^2=0
    rw [root]
    linear_combination ds/4

/-- Exact modulus deficit and the uniform inverse-square bound at radius ρ. -/
theorem threshold_direction_deficit {u v ρ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hρ : 0 < ρ) (radius : ρ^2 = u^2+v^2) :
    let r := thresholdSquared u v
    let δ := (v/ρ)^2-r
    ρ^2*δ = r*(1-r) ∧ 0 < δ ∧ δ ≤ 1/(4*ρ^2) := by
  intro r δ
  obtain ⟨hr,hr1,quad⟩ := threshold_quadratic hu hv
  change r^2-(1+u^2+v^2)*r+v^2=0 at quad
  have id : ρ^2*δ=r*(1-r) := by
    dsimp only [δ]
    rw [mul_sub,div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 hρ.ne'),radius]
    linarith only [quad]
  refine ⟨id, pos_of_mul_pos_right (id.symm ▸ mul_pos hr (sub_pos.mpr hr1)) (sq_nonneg ρ), ?_⟩
  apply (le_div_iff₀ (by positivity : 0 < 4*ρ^2)).mpr
  nlinarith [sq_nonneg (2*r-1)]

end SE2Inverse.ZeroHeading
