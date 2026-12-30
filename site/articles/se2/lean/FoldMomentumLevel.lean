import Mathlib.Analysis.SpecialFunctions.Sqrt
import SE2Conjugate.FoldClockPlane
noncomputable section
namespace SE2Inverse
open Real Filter
open scoped Topology

/-- Differentiate the momentum along a differentiable graph of a constant
V level. A positive first partial of V fixes the orientation. -/
theorem fold_momentum_level {V P : ℝ×ℝ → ℝ} {x : ℝ → ℝ} {y w : ℝ}
    (dx : DifferentiableAt ℝ x y)
    (level : ∀ᶠ s in 𝓝 y, V (x s,s)=V (x y,y))
    (dv : DifferentiableAt ℝ V (x y,y)) (dp : DifferentiableAt ℝ P (x y,y))
    (positive : 0<P (x y,y)) (vx : 0<fderiv ℝ V (x y,y) (1,0)) :
    let p := (x y,y)
    let det := fderiv ℝ V p (1,0)*fderiv ℝ P p (0,1)-fderiv ℝ V p (0,1)*fderiv ℝ P p (1,0)
    HasDerivAt (fun s => 2*sqrt (P (x s,s))/(1+w^2))
      (det/((1+w^2)*sqrt (P p)*fderiv ℝ V p (1,0))) y := by
  intro p det
  have path : HasDerivAt (fun s => (x s,s)) (deriv x y,1) y := dx.hasDerivAt.prodMk (hasDerivAt_id' y)
  have van := (dv.hasFDerivAt.comp_hasDerivAt (f:=fun s => (x s,s)) y path).unique
    ((hasDerivAt_const y _).congr_of_eventuallyEq level)
  have slope := (((dp.hasFDerivAt.comp_hasDerivAt (f:=fun s => (x s,s)) y path).sqrt positive.ne').const_mul 2).div_const (1+w^2)
  apply slope.congr_deriv
  have split : (deriv x y,(1:ℝ))=deriv x y • ((1,0):ℝ×ℝ)+(0,1) := by ext <;> simp
  rw [split,map_add,map_smul] at van ⊢
  simp only [smul_eq_mul] at van ⊢
  dsimp only [det,p,Function.comp_apply]
  field_simp [vx.ne', (sqrt_pos.mpr positive).ne',show 1+w^2≠0 by positivity]
  linear_combination fderiv ℝ P (x y,y) (1,0)*van
end SE2Inverse
