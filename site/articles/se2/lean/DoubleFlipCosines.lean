import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

noncomputable section
namespace DoubleFlip
open Real

/-- The two signed endpoint cosines in the inner-cone scaling. -/
def coneLeftCos (k κ t : ℝ) := k*cos (t-(π/2+κ*t))
def coneRightCos (k κ t : ℝ) := k*cos (t+(π/2+κ*t))

theorem endpoint_cosine_remainders (k κ t : ℝ) :
    |coneLeftCos k κ t-k*(1-κ)*t| ≤ |k| * |(1-κ)*t|^3/6 ∧
    |coneRightCos k κ t+k*(1+κ)*t| ≤ |k| * |(1+κ)*t|^3/6 := by
  have left : coneLeftCos k κ t=k*sin ((1-κ)*t) := by
    unfold coneLeftCos
    rw [show t-(π/2+κ*t)=(1-κ)*t-π/2 by ring,cos_sub_pi_div_two]
  have right : coneRightCos k κ t= -k*sin ((1+κ)*t) := by
    unfold coneRightCos
    rw [show t+(π/2+κ*t)=(1+κ)*t+π/2 by ring,cos_add_pi_div_two]; ring
  rw [left,right]
  constructor
  · rw [show k*sin ((1-κ)*t)-k*(1-κ)*t= -(k*(((1-κ)*t)-sin ((1-κ)*t))) by ring,abs_neg,abs_mul]
    linarith only [mul_le_mul_of_nonneg_left (abs_sub_sin_le ((1-κ)*t)) (abs_nonneg k)]
  · rw [show -k*sin ((1+κ)*t)+k*(1+κ)*t=k*((1+κ)*t-sin ((1+κ)*t)) by ring,abs_mul]
    linarith only [mul_le_mul_of_nonneg_left (abs_sub_sin_le ((1+κ)*t)) (abs_nonneg k)]

private theorem square_error (v : ℝ) : |sin v^2-v^2|≤|v|^4/3 := by
  rw [show sin v^2-v^2= -(v-sin v)*(sin v+v) by ring, abs_mul,abs_neg]
  have sum : |sin v+v|≤2*|v| := (abs_add_le ..).trans (by linarith [abs_sin_le_abs (x:=v)])
  calc
    _ ≤ (|v|^3/6)*(2*|v|) := mul_le_mul (abs_sub_sin_le v) sum (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The physical product χ has an explicit fourth-order remainder.
This bound also holds when either endpoint cosine vanishes. -/
theorem cosine_product_remainder (k κ t : ℝ) :
    |coneLeftCos k κ t*coneRightCos k κ t-k^2*(κ^2-1)*t^2|
      ≤ k^2*(κ^4+1)*t^4/3 := by
  have id : coneLeftCos k κ t*coneRightCos k κ t=k^2*(sin (κ*t)^2-sin t^2) := by
    unfold coneLeftCos coneRightCos
    rw [show t-(π/2+κ*t)=(t-κ*t)-π/2 by ring,cos_sub_pi_div_two,
      show t+(π/2+κ*t)=(t+κ*t)+π/2 by ring,cos_add_pi_div_two,sin_sub,sin_add]
    linear_combination k^2*(sin (κ*t))^2*(sin_sq_add_cos_sq t) -
      k^2*(sin t)^2*(sin_sq_add_cos_sq (κ*t))
  rw [id,show k^2*(sin (κ*t)^2-sin t^2)-k^2*(κ^2-1)*t^2 =
    k^2*((sin (κ*t)^2-(κ*t)^2)-(sin t^2-t^2)) by ring,abs_mul,abs_of_nonneg (sq_nonneg k)]
  have sum := (abs_sub_le (sin (κ*t)^2-(κ*t)^2) 0 (sin t^2-t^2))
  simp only [sub_zero,zero_sub,abs_neg] at sum
  have h := mul_le_mul_of_nonneg_left (sum.trans (add_le_add (square_error _) (square_error _))) (sq_nonneg k)
  rw [←abs_pow,abs_of_nonneg (show 0≤(κ*t)^4 by positivity),
      ←abs_pow,abs_of_nonneg (show 0≤t^4 by positivity)] at h
  exact h.trans_eq (by ring)

/-- The leading coefficient of the scaled critical numerator approaches
β(1-κ²), with no division by κ-1 or κ+1. -/
theorem critical_leading_error {k t : ℝ} (hk : k≠0) (ht : t≠0) (κ β : ℝ) :
    |(-β)*(coneLeftCos k κ t*coneRightCos k κ t)/(k^2*t^2)-β*(1-κ^2)|
      ≤ |β| * (κ^4+1)*t^2/3 := by
  let χ := coneLeftCos k κ t*coneRightCos k κ t
  have eq : -β*χ/(k^2*t^2)-β*(1-κ^2)=
      -β*(χ-k^2*(κ^2-1)*t^2)/(k^2*t^2) := by
    field_simp [hk,ht]; ring
  change |(-β)*χ/(k^2*t^2)-β*(1-κ^2)|≤_
  rw [eq,abs_div,abs_mul,abs_neg,abs_of_pos (mul_pos (sq_pos_of_ne_zero hk) (sq_pos_of_ne_zero ht))]
  apply (div_le_iff₀ (mul_pos (sq_pos_of_ne_zero hk) (sq_pos_of_ne_zero ht))).mpr
  exact (mul_le_mul_of_nonneg_left (cosine_product_remainder k κ t) (abs_nonneg β)).trans_eq (by ring)

end DoubleFlip
