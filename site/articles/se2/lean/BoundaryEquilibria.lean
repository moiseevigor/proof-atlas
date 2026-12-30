import SE2Conjugate.NonoscillatingWinding

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- Neither equilibrium class reaches a boundary pose, in any winding class,
even before the large-radius restriction of the full-fiber proposition. -/
theorem boundary_heading_no_equilibria {a b T R θ : ℝ} (ab : a*b=0) (time : 0≤T)
    (radius : R≠0) (angle : θ∈Ioo (-π) π) (head : θ≠0) (ℓ : ℤ)
    (f : ℝ → State) (hf : ∀ t, HasDerivAt f (hamiltonianField (f t)) t)
    (init : f 0=![0,0,0,a,b,0]) :
    ¬(f T 0= -R*cos θ ∧ f T 1= -R*sin θ ∧ f T 2=θ+(ℓ:ℝ)*(2*π)) := by
  apply equilibrium_excludes_target ab time _ angle head ℓ f hf init
  by_cases h : cos θ=0
  · right
    apply mul_ne_zero (neg_ne_zero.mpr radius)
    intro q
    simpa [h,q] using sin_sq_add_cos_sq θ
  · exact Or.inl (mul_ne_zero (neg_ne_zero.mpr radius) h)

end JacobiConcrete.Winding
