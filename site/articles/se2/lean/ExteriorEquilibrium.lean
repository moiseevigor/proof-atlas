import SE2Conjugate.NonoscillatingWinding

namespace JacobiConcrete.Winding
open Real Set

/-- Neither equilibrium momentum reaches an exterior ray in any winding class. -/
theorem exterior_target_no_equilibrium {α θ R a b T : ℝ} (ha : |α| < π/2)
    (ht : |θ| < π) (ext : π/2 < |α-θ|) (radius : 0<R)
    (ab : a*b=0) (time : 0≤T) (ℓ : ℤ)
    (f : ℝ → State) (hf : ∀ t, HasDerivAt f (hamiltonianField (f t)) t)
    (init : f 0=![0,0,0,a,b,0]) :
    ¬(f T 0=R*sin α ∧ f T 1= -R*cos α ∧ f T 2=θ+(ℓ:ℝ)*(2*π)) := by
  have head : θ≠0 := by
    rintro rfl
    simp only [sub_zero] at ext
    exact ha.asymm ext
  exact equilibrium_excludes_target ab time
    (Or.inr (mul_ne_zero (neg_ne_zero.mpr radius.ne') (cos_pos_of_mem_Ioo (abs_lt.mp ha)).ne'))
    (abs_lt.mp ht) head ℓ f hf init

end JacobiConcrete.Winding
