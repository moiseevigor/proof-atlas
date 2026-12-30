import SE2Conjugate.FoldMomentumPotential
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real

/-- Derivative of the certificate potential along any scalar parameter.
The two chart columns follow by varying ξ and ζ separately. -/
theorem fold_momentum_potential_rate {m r : ℝ → ℝ} {M R t w : ℝ}
    (dm : HasDerivAt m M t) (dr : HasDerivAt r R t) (hm : m t≠0)
    (hr : r t≠0) (hd : 1-r t≠0) :
    HasDerivAt (fun s => foldMomentumPotential (m s) (r s) w)
      (-M/(m t^2*(1-r t))+((1-m t)/(m t*(1-r t)^2)-w^2/r t^2)*R) t := by
  apply ((((dm.const_sub 1).div (dm.mul (dr.const_sub 1)) (mul_ne_zero hm hd)).add
    ((hasDerivAt_const t (w^2)).div dr hr))).congr_deriv
  simp only [Pi.mul_apply]
  field_simp [hm,hr,hd];ring

/-- Both partial derivatives evaluated by E119 in its actual logarithmic
modulus and trigonometric amplitude coordinates. -/
theorem fold_momentum_box_rates (x y : ℝ) :
    let m := fun t => 1-16/25*exp (-t)
    let r := fun t s => 9/25+(m t-9/25)*sin (π/2*s)^2
    let P := fun t s => foldMomentumPotential (m t) (r t s) (3/4)
    let g := 1-m x
    let v := π/2*y
    let Pr := (1-m x)/(m x*(1-r x y)^2)-(3/4)^2/(r x y)^2
    m x≠0 → r x y≠0 → 1-r x y≠0 →
    HasDerivAt (fun t => P t y) (-g/(m x^2*(1-r x y))+Pr*(g*sin v^2)) x ∧
    HasDerivAt (P x) (Pr*(π*(m x-9/25)*sin v*cos v)) y := by
  intro m r P g v Pr hm hr hd
  have dm : HasDerivAt m g x := by
    apply (((((hasDerivAt_id' x).neg.exp).const_mul (16/25)).const_sub 1)).congr_deriv
    dsimp [g,m];ring
  have rx : HasDerivAt (fun t => r t y) (g*sin v^2) x :=
    (((dm.sub_const (9/25)).mul_const _).const_add _)
  have ry : HasDerivAt (r x) (π*(m x-9/25)*sin v*cos v) y := by
    apply ((((((hasDerivAt_id' y).const_mul (π/2)).sin.pow 2).const_mul (m x-9/25)).const_add (9/25))).congr_deriv
    dsimp [v];ring
  refine ⟨fold_momentum_potential_rate dm rx hm hr hd,?_⟩
  simpa only [neg_zero,zero_div,zero_add] using
    (fold_momentum_potential_rate (w:=3/4) (hasDerivAt_const y (m x)) ry hm hr hd)
end JacobiConcrete.HalfTurn
