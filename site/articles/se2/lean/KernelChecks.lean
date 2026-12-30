import SE2Conjugate.ArticleBridges

namespace AtlasKernel

-- The published step, with its original normalization.
example {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] ℝ) (u v ξ : V) (a b t : ℝ)
    (hu : L u = 0) (hv : L v = 0) (hξ : L ξ = 1)
    (hk : a • u + b • v + t • ξ = 0) : t = 0 :=
  SE2Article.kernel_time L u v ξ a b t hu hv hξ hk

-- What can the projected equation alone force for arbitrary coefficients?
theorem scalarCriterion (x y z : ℝ) :
    (∀ a b t : ℝ, a*x + b*y + t*z = 0 → t = 0) ↔ x = 0 ∧ y = 0 ∧ z ≠ 0 := by
  constructor
  · intro h
    exact ⟨h (-z) 0 x (by ring), h 0 (-z) y (by ring),
      fun hz => one_ne_zero (h 0 0 1 (by simp [hz]))⟩
  · rintro ⟨hx, hy, hz⟩ a b t eq
    exact (mul_eq_zero.mp (show t*z = 0 by simpa [hx,hy] using eq)).resolve_right hz

theorem nonzeroPairing {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] ℝ) (u v ξ : V) (a b t : ℝ)
    (hu : L u = 0) (hv : L v = 0) (hξ : L ξ ≠ 0)
    (hk : a • u + b • v + t • ξ = 0) : t = 0 := by
  apply (scalarCriterion (L u) (L v) (L ξ)).mpr ⟨hu,hv,hξ⟩ a b t
  simpa using congrArg L hk

-- After removing time, a heading row gives containment. A nonzero
-- kernel witness promotes that inclusion to equality of the two lines.
theorem angularKernel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : (ℝ × ℝ) →ₗ[ℝ] V) (A B : ℝ)
    (row : A ≠ 0 ∨ B ≠ 0)
    (head : ∀ v, D v = 0 → A * v.1 + B * v.2 = 0)
    (singular : ∃ w, w ≠ 0 ∧ D w = 0) :
    (B, -A) ≠ (0 : ℝ × ℝ) ∧ ∀ v, D v = 0 ↔ ∃ r : ℝ, v = r • (B, -A) := by
  have contain (v : ℝ × ℝ) (hv : D v = 0) : ∃ r : ℝ, v = r • (B, -A) := by
    have eq := head v hv
    rcases row with ha | hb
    · refine ⟨-v.2 / A, ?_⟩
      apply Prod.ext
      · change v.1 = -v.2 / A * B
        field_simp
        linear_combination eq
      · change v.2 = -v.2 / A * -A
        field_simp
    · refine ⟨v.1 / B, ?_⟩
      apply Prod.ext
      · change v.1 = v.1 / B * B
        field_simp
      · change v.2 = v.1 / B * -A
        field_simp
        linear_combination eq
  obtain ⟨w, hw, hDw⟩ := singular
  obtain ⟨r, hr⟩ := contain w hDw
  have nz : r ≠ 0 := by rintro rfl; simp [hr] at hw
  have gn : (B, -A) ≠ (0 : ℝ × ℝ) := by intro h; simp [hr, h] at hw
  rw [hr, map_smul] at hDw
  have hg : D (B, -A) = 0 := (smul_eq_zero.mp hDw).resolve_left nz
  refine ⟨gn, fun v => ⟨contain v, ?_⟩⟩
  rintro ⟨l, rfl⟩
  rw [map_smul, hg, smul_zero]

-- This implication uses only the signed product. The example below
-- tests that inference in scalar algebra, without any geometric identities.
theorem rowOfSign (s A B C E : ℝ) (positive : 0 < (-s) * (B*C - A*E)) :
    A ≠ 0 ∨ B ≠ 0 := by
  by_contra! h
  simp [h.1, h.2] at positive

theorem signAllowsZeroFirst :
    ∃ s A B C E : ℝ, 0 < (-s) * (B*C - A*E) ∧ A = 0 := by
  exact ⟨-1, 0, 1, 1, 0, by norm_num⟩

#print axioms AtlasKernel.rowOfSign
#print axioms AtlasKernel.signAllowsZeroFirst
#print axioms AtlasKernel.angularKernel
#print axioms AtlasKernel.scalarCriterion
#print axioms AtlasKernel.nonzeroPairing
end AtlasKernel
