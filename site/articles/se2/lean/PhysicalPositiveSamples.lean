import SE2Conjugate.PhysicalFrameCurvature

noncomputable section
namespace SE2Inverse.Trial.Frame
open Set Real Filter
open scoped Topology

def scaledCurvature (θ b v t a : ℝ) :=
  t^3 * deriv (deriv (fun h => (trial θ (a/t) (v,b)).slopeLevel (tan (v+h/2)))) 0

/-- The measured physical curvature has a single cubic representation on
the entire positive half-line, including all four positive sample drifts. -/
theorem positive_curvature_representation {θ b v t : ℝ} (ht : 0<t)
    (hv : v∈Ioo (-(π/2)) (π/2)) (adm : (trial θ 1 (v,b)).Admissible) (n : ℝ) :
    ∃ c : Fin 4 → ℝ, ∀ x>0, n*scaledCurvature θ b v t x =
      c 0+c 1*x+c 2*x^2+c 3*x^3 := by
  obtain ⟨c₀,c₁,c₂,c₃,H⟩ := physical_curvature_cubic ht.ne' hv adm
  refine ⟨![n*c₀,n*c₁,n*c₂,n*c₃],?_⟩
  intro x hx
  have d := H x (admissible_at_positive hv adm (div_pos hx ht))
  change scaledCurvature θ b v t x=_ at d
  rw [d]; simp; ring

end SE2Inverse.Trial.Frame
