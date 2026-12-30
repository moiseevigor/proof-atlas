import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
noncomputable section
namespace SE2Inverse
open Real

/-- Pull back the Jacobi subtraction formulas for spatial momentum through
the inverse half-angle map on a fixed-heading slice. The vector (u,v) is
arbitrary, including at a singular endpoint. -/
theorem fold_momentum_pullback {k d S C h D z w : ℝ} (hk : k ≠ 0) (hd : d ≠ 0)
    (heading : k*S*h=w*d) (u v : ℝ) :
    let H := d^2*(1+w^2)
    let px := (-z*C*d+S*h*D)/H
    let py := -(D*d+k^2*z*S*h*C)/(k*H)
    px*(2*(w*u-v)/(1+w^2))+py*(-2*(u+w*v)/(1+w^2)) =
      (2*D/(k*d*(1+w^2)))*u+(2*z*C/(d*(1+w^2)))*v := by
  intro H px py
  have pos : 0 < 1+w^2 := by positivity
  have sh : S*h=w*d/k := (eq_div_iff hk).2 (by simpa only [mul_assoc, mul_comm k] using heading)
  dsimp only [px,py,H]
  rw [show k^2*z*S*h*C=k^2*z*(S*h)*C by ring, sh]
  field_simp [hk,hd,pos.ne']
  ring

/-- For differentiable endpoint paths at fixed heading, a spatial first
variation yields the manuscript's two chart coefficients. -/
theorem fold_clock_chart_variation {k d S C h D z w t u v : ℝ} {T U V : ℝ → ℝ}
    (hk : k≠0) (hd : d≠0) (heading : k*S*h=w*d)
    (du : HasDerivAt U u t) (dv : HasDerivAt V v t)
    (spatial : let X := fun s => 2*(w*U s-V s)/(1+w^2)
               let Y := fun s => -2*(U s+w*V s)/(1+w^2)
               let H := d^2*(1+w^2)
               HasDerivAt T (((-z*C*d+S*h*D)/H)*deriv X t+
                 (-(D*d+k^2*z*S*h*C)/(k*H))*deriv Y t) t) :
    HasDerivAt T ((2*D/(k*d*(1+w^2)))*u+(2*z*C/(d*(1+w^2)))*v) t := by
  have dx : HasDerivAt (fun s => 2*(w*U s-V s)/(1+w^2)) _ t :=
    ((((du.const_mul w).sub dv).const_mul 2).div_const _)
  have dy : HasDerivAt (fun s => -2*(U s+w*V s)/(1+w^2)) _ t :=
    (((du.add (dv.const_mul w)).const_mul (-2)).div_const _)
  dsimp only at spatial
  rw [dx.deriv,dy.deriv,fold_momentum_pullback hk hd heading u v] at spatial
  exact spatial
end SE2Inverse
