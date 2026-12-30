import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

open Real

namespace SE2.InversionChart

/-- In the rotating frame the spatial endpoint is Z e + B e_perp. -/
noncomputable def endpoint (Z : ℝ → ℝ → ℝ) (a B : ℝ) : ℝ × ℝ :=
  (Z a B * cos a - B * sin a, Z a B * sin a + B * cos a)

/-- The determinant of the actual two spatial columns at fixed heading. -/
theorem spatial_determinant {Z : ℝ → ℝ → ℝ} {a B u v : ℝ}
    (ha : HasDerivAt (fun t => Z t B) u a)
    (hb : HasDerivAt (Z a) v B) :
    deriv (fun t => (endpoint Z t B).1) a * deriv (fun t => (endpoint Z a t).2) B -
    deriv (fun t => (endpoint Z t B).2) a * deriv (fun t => (endpoint Z a t).1) B =
    u - B - Z a B * v := by
  unfold endpoint
  simp only
  have xa := ((ha.mul (hasDerivAt_cos a)).sub ((hasDerivAt_sin a).const_mul B)).deriv
  have yb := ((hb.mul_const (sin a)).add ((hasDerivAt_id B).mul_const (cos a))).deriv
  have ya := ((ha.mul (hasDerivAt_sin a)).add ((hasDerivAt_cos a).const_mul B)).deriv
  have xb := ((hb.mul_const (cos a)).sub ((hasDerivAt_id B).mul_const (sin a))).deriv
  simp only [Pi.mul_def, Pi.sub_def, Pi.add_def, id_eq] at xa yb ya xb
  rw [xa, yb, ya, xb]
  linear_combination (u - B - Z a B * v) * Real.sin_sq_add_cos_sq a

/-- The transverse column has a unit component in the perpendicular direction. -/
theorem transverse_component {Z : ℝ → ℝ → ℝ} {a B v : ℝ}
    (hb : HasDerivAt (Z a) v B) :
    -sin a * deriv (fun t => (endpoint Z a t).1) B +
      cos a * deriv (fun t => (endpoint Z a t).2) B = 1 := by
  have yb := ((hb.mul_const (sin a)).add ((hasDerivAt_id B).mul_const (cos a))).deriv
  have xb := ((hb.mul_const (cos a)).sub ((hasDerivAt_id B).mul_const (sin a))).deriv
  simp only [Pi.sub_def, Pi.add_def, id_eq] at yb xb
  change -sin a * deriv (fun t => Z a t * cos a - t * sin a) B +
    cos a * deriv (fun t => Z a t * sin a + t * cos a) B = 1
  rw [yb, xb]
  linear_combination Real.sin_sq_add_cos_sq a

/-- At an integer intersection the residual derivative loses its length-derivative
term. The change from orientation to slope contributes the factor 1 + z². -/
theorem residual_derivative {L N z : ℝ → ℝ} {a n l d : ℝ}
    (hL : HasDerivAt L l a) (hN : HasDerivAt N d (z a))
    (hz : HasDerivAt z (1 + z a ^ 2) a) (hit : N (z a) = n) :
    HasDerivAt (fun t => L t * (N (z t) - n)) (L a * (1 + z a ^ 2) * d) a := by
  have h := hL.mul ((hN.comp a hz).sub_const n)
  simpa only [Pi.mul_def, Function.comp_apply, hit, sub_self, mul_zero, zero_add, mul_comm d (1 + z a ^ 2), mul_assoc] using h

/-- The derivative of the fixed-target residual at a hit is the negative
spatial determinant. The target coordinates obey A' = B and B' = -A. -/
theorem residual_at_hit {Z : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    {A B : ℝ → ℝ} {a : ℝ} (hZ : HasFDerivAt Z D (a, B a))
    (hA : HasDerivAt A (B a) a) (hB : HasDerivAt B (-A a) a)
    (hit : A a = Z (a, B a)) :
    HasDerivAt (fun t => A t - Z (t, B t))
      (-(D (1, 0) - B a - Z (a, B a) * D (0, 1))) a := by
  have path : HasDerivAt (fun t => (t, B t)) (1, -A a) a := HasDerivAt.prodMk (hasDerivAt_id a) hB
  have comp : HasDerivAt (fun t => Z (t, B t)) (D (1, -A a)) a := hZ.comp_hasDerivAt a path
  have linear : D (1, -A a) = D (1, 0) + (-A a) * D (0, 1) := by
    have split : ((1, -A a) : ℝ × ℝ) = (1, 0) + (-A a) • (0, 1) := by ext <;> simp
    rw [split, map_add, map_smul]; rfl
  have h := hA.sub comp
  change HasDerivAt (fun t => A t - Z (t, B t)) (B a - D (1, -A a)) a at h
  convert h using 1
  rw [linear, hit]
  ring

/-- The nonzero determinant criterion in the scalar chart, conditional on its
local reconstruction identity and the indicated derivatives. -/
theorem regular_iff_slope {Z : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    {A B L N z : ℝ → ℝ} {a n l d : ℝ}
    (hZ : HasFDerivAt Z D (a, B a)) (hA : HasDerivAt A (B a) a)
    (hB : HasDerivAt B (-A a) a) (hit : A a = Z (a, B a))
    (hL : HasDerivAt L l a) (len : 0 < L a) (hN : HasDerivAt N d (z a))
    (hz : HasDerivAt z (1 + z a ^ 2) a) (level : N (z a) = n)
    (reconstruct : (fun t => A t - Z (t, B t)) =ᶠ[nhds a]
      fun t => L t * (N (z t) - n)) :
    D (1, 0) - B a - Z (a, B a) * D (0, 1) ≠ 0 ↔ d ≠ 0 := by
  have residual := residual_at_hit hZ hA hB hit
  have scalar := (residual_derivative hL hN hz level).congr_of_eventuallyEq reconstruct
  have eqn := residual.unique scalar
  have factor : 0 < 1 + z a ^ 2 := by positivity
  constructor
  · intro nonzero zero
    rw [zero, mul_zero] at eqn
    exact nonzero (neg_eq_zero.mp eqn)
  · intro slope zero
    rw [zero, neg_zero] at eqn
    exact (mul_ne_zero (mul_ne_zero len.ne' factor.ne') slope) eqn.symm

end SE2.InversionChart
