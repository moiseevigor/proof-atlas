import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace SE2Inverse.Separatrix
open Real Set

private theorem positive_from_zero {f g : ℝ → ℝ} (hz : f 0 = 0)
    (derivative : ∀ x, HasDerivAt f (g x) x) (positive : ∀ x, 0<x → 0<g x)
    {x : ℝ} (hx : 0<x) : 0<f x := by
  have monotone := strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ))
    ((continuous_iff_continuousAt.mpr fun y => (derivative y).continuousAt).continuousOn) (fun y hy => by
      rw [(derivative y).deriv]
      exact positive y (by simpa only [interior_Ici,mem_Ioi] using hy))
  simpa only [hz] using monotone (show (0:ℝ)∈Ici 0 from (le_refl (0:ℝ))) hx.le hx

/-- The sign needed for the negative second derivative of the radial coordinate. -/
theorem hyperbolic_deficit_pos {x : ℝ} (hx : 0<x) :
    0 < x*cosh x + 2*x - 3*sinh x := by
  have first (y : ℝ) (hy : 0<y) : 0<y*cosh y-sinh y := by
    apply positive_from_zero (f:=fun z => z*cosh z-sinh z) (g:=fun z => z*sinh z) (by simp) _ _ hy
    · intro z
      apply (((hasDerivAt_id' z).mul (hasDerivAt_cosh z)).sub (hasDerivAt_sinh z)).congr_deriv
      ring
    · intro z hz
      exact mul_pos hz (sinh_pos_iff.mpr hz)
  have second (y : ℝ) (hy : 0<y) : 0<y*sinh y-2*cosh y+2 := by
    apply positive_from_zero (f:=fun z => z*sinh z-2*cosh z+2) (g:=fun z => z*cosh z-sinh z) (by simp) _ first hy
    intro z
    apply ((((hasDerivAt_id' z).mul (hasDerivAt_sinh z)).sub ((hasDerivAt_cosh z).const_mul 2)).add_const 2).congr_deriv
    ring
  apply positive_from_zero (f:=fun z => z*cosh z+2*z-3*sinh z) (g:=fun z => z*sinh z-2*cosh z+2) (by simp) _ second hx
  intro z
  apply ((((hasDerivAt_id' z).mul (hasDerivAt_cosh z)).add ((hasDerivAt_id' z).const_mul 2)).sub
    ((hasDerivAt_sinh z).const_mul 3)).congr_deriv
  ring

/-- The difficult sign in the formula for the radial second derivative. -/
theorem radial_bracket_neg {p : ℝ} (hp : 0<p) :
    cosh p/sinh p-p/(sinh p)^2-2*(p*cosh p/sinh p-1)*(cosh p/sinh p)<0 := by
  have hs : 0<sinh p := sinh_pos_iff.mpr hp
  have pos := hyperbolic_deficit_pos (x:=2*p) (by linarith)
  rw [cosh_two_mul,sinh_two_mul,cosh_sq] at pos
  field_simp [hs.ne']
  nlinarith only [pos, mul_pos hp hs, cosh_sq p,
    congrArg (fun z : ℝ => p*z) (cosh_sq p)]

end SE2Inverse.Separatrix
