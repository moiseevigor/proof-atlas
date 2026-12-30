import SE2Conjugate.ShortArcQuadratic

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real JacobiConcrete

/-- The remaining circle identity used to reduce the critical cubic. -/
theorem short_arc_square {m c₀ c₁ s₀ d₀ s₁ d₁ r : ℝ}
    (c0 : c₀^2+s₀^2=m) (d0 : d₀^2+s₀^2=1)
    (c1 : c₁^2+s₁^2=m) (d1 : d₁^2+s₁^2=1)
    (base : c₀-c₁≠0) (rate : (c₀-c₁)*r=s₁*d₁-s₀*d₀) :
    (s₀*d₀+c₀*r)^2=m*(1-m)+c₀*c₁*(r^2+1-2*m+c₀^2+c₀*c₁+c₁^2) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 base : (c₀-c₁)^2≠0)
  linear_combination c₀*(c₀-c₁)*short_arc_product_square c1 d1 -
    c₁*(c₀-c₁)*short_arc_product_square c0 d0 +
    c₀*(c₀-c₁)*((c₀-c₁)*r+s₁*d₁+s₀*d₀)*rate

def shortArcCubic (m c₀ c₁ r g h ω β z : ℝ) :=
  let χ := c₀*c₁
  let u := c₀+c₁
  let α := χ*(h+m)+m*(m-r^2)
  let δ := (2*χ+m)*g-2*m*u*r
  let ε := χ^2-m*(c₀^2+c₁^2)
  (ω*α-m*(2*g+u*r)) + (ω*δ+β*α+χ*(h-m)+m*(m-u^2+r^2))*z +
    (ω*ε+β*δ+(2*χ-m)*g+m*u*r)*z^2 + (β*ε+χ^2)*z^3

/-- Differentiate the physical numerator after its factorization, using
the critical-point rate of the elliptic increment Z. -/
theorem short_arc_cubic_derivative {t m c₀ c₁ ω β : ℝ} (hm : m≠0)
    (B z g h χ Z : ℝ→ℝ) (r : ℝ)
    (product : χ t=c₀*c₁)
    (shape : h t=r^2+1-2*m+c₀^2+c₀*c₁+c₁^2)
    (square : (g t)^2=m*(1-m)+χ t*h t)
    (value : Z t=B t*(ω+β*z t))
    (dB : HasDerivAt B (-B t*z t/2) t)
    (dz : HasDerivAt z ((1+(z t)^2)/2) t)
    (dg : HasDerivAt g ((1-2*m-2*χ t+r^2+(c₀+c₁)*r*z t)/2) t)
    (dh : HasDerivAt h (-2*g t-(c₀+c₁)*r/2+z t*(r^2+(c₀+c₁)^2/2-χ t)) t)
    (dχ : HasDerivAt χ (((c₀+c₁)*r+((c₀+c₁)^2-2*χ t)*z t)/2) t)
    (dZ : HasDerivAt Z (-(B t)/(2*m)*((g t+χ t*z t)*(ω+(β+1)*z t)+m)) t) :
    HasDerivAt (fun x => B x^2*(h x+z x*g x)-B x*(χ x*z x+g x)*Z x)
      (B t^2/(2*m)*shortArcCubic m c₀ c₁ r (g t) (h t) ω β (z t)) t := by
  apply (((dB.pow 2).mul (dh.add (dz.mul dg))).sub ((dB.mul ((dχ.mul dz).add dg)).mul dZ)).congr_deriv
  simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,value,product,shape] at *
  unfold shortArcCubic
  field_simp [hm]
  ring_nf at square ⊢
  linear_combination (B t)^2*(ω+(β+1)*z t)*square

/-- Transfer a checked numerator derivative to the actual angular level
curvature, only at a physical stationary point. -/
theorem short_arc_curvature_transfer (I : Trial) {t : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (heading : sin I.θ≠0) (adm : (angleTrial I t).Admissible)
    (P : ℝ) :
    let T := angleTrial I t
    let N := fun q => I.slopeLevel (angleTrial I q).z
    deriv N t=0 → HasDerivAt (physicalNumerator I) (T.B^2*P/(2*T.m)) t →
    deriv (deriv N) t = T.B*P/(4*T.m*(1-T.m)*Floquet.length (sqrt T.m)) := by
  intro T N crit rate
  have E := ((critical_second_rate I low high heading adm crit).unique rate)
  change 2*T.B*(1-T.m)*Floquet.length (sqrt T.m)*deriv (deriv N) t=T.B^2*P/(2*T.m) at E
  have bn : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  have mn : T.m≠0 := adm.2.2.2.1.ne'
  have on : 1-T.m≠0 := by linarith only [adm.2.2.2.2]
  have ln : Floquet.length (sqrt T.m)≠0 := ((T.residual_range adm).1.trans (T.residual_range adm).2).ne'
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) mn) on) ln)).mpr
  field_simp [mn] at E
  linear_combination E

end SE2Inverse.Trial.Chart
