import SE2Conjugate.FirstTimeAtlas

namespace AtlasContinuity
open JacobiConcrete JacobiConcrete.FirstRoot

-- Recover the paper's real phase from the unit-turn coordinate.
theorem real_lift (k : Modulus) (ψ : ℝ) :
    rootOnTurns (k, ((ψ / (2 * K k) : ℝ) : AddCircle (1 : ℝ))) = scaled (k, ψ) := by
  rw [rootOnTurns_coe]
  have h : 0 < K k := (full k.1 k.2.1 k.2.2).K_pos
  rw [mul_div_cancel₀ _ (by positivity : 2 * K k ≠ 0)]

-- Dropping compactness from the general closed-graph argument is unsafe.
-- Real inversion takes the value zero at zero.
theorem graph_closed : IsClosed {z : ℝ × ℝ | z.1⁻¹ = z.2} := by
  have E : {z : ℝ × ℝ | z.1⁻¹ = z.2} =
      {z | z.1 * z.2 = 1} ∪ {((0,0) : ℝ × ℝ)} := by
    ext ⟨x,y⟩
    change x⁻¹ = y ↔ x * y = 1 ∨ (x,y) = ((0,0) : ℝ × ℝ)
    by_cases h : x = 0
    · simp [h, eq_comm]
    · constructor
      · rintro rfl
        exact Or.inl (mul_inv_cancel₀ h)
      · rintro (eq | eq)
        · exact mul_left_cancel₀ h ((mul_inv_cancel₀ h).trans eq.symm)
        · exact (h (congrArg Prod.fst eq)).elim
  rw [E]
  exact (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).union isClosed_singleton

theorem graph_discontinuous : ¬ Continuous (fun x : ℝ => x⁻¹) := by
  intro h
  have c : Continuous (fun x : ℝ => x * x⁻¹) := continuous_id.mul h
  obtain ⟨δ, hd, near⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := 0)) 1 zero_lt_one
  have half : 0 < δ / 2 := by positivity
  have bad := near (show dist (δ / 2) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos half]
    linarith)
  change dist (δ / 2 * (δ / 2)⁻¹) (0 * (0 : ℝ)⁻¹) < 1 at bad
  rw [mul_inv_cancel₀ half.ne', zero_mul, Real.dist_eq] at bad
  norm_num at bad

#print axioms real_lift
#print axioms graph_closed
#print axioms graph_discontinuous
end AtlasContinuity
