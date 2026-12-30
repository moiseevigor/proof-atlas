import SE2Conjugate.DoubleFlipCurvatureJet
import SE2Conjugate.DoubleFlipCosines
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

noncomputable section
namespace DoubleFlip
open Real

/-- Longitudinal and transverse components of a fixed spatial target in
the frame at the half-angle v. -/
def longitudinal (x y v : ℝ) := x*sin v-y*cos v
def transverse (x y v : ℝ) := x*cos v+y*sin v

def scaledWidth (k κ a t w : ℝ) :=
  2*k*sinc t*cos (κ*t)*cos (t^2*w/2)-a*(w/2)*sinc (t^2*w/2)

def driftRemainder (k κ a t w : ℝ) :=
  -a*(w^2/8)*sinc (t^2*w/4)^2+k*w*sinc t*cos (κ*t)*sinc (t^2*w/2)

private theorem sine_as_sinc (z : ℝ) : sin z=z*sinc z := by
  by_cases h : z=0
  · simp [h]
  · rw [sinc_of_ne_zero h]; field_simp

private theorem central_width (k κ t : ℝ) :
    coneLeftCos k κ t-coneRightCos k κ t=2*k*sin t*cos (κ*t) := by
  unfold coneLeftCos coneRightCos
  rw [show t-(π/2+κ*t)=(t-κ*t)-π/2 by ring,cos_sub_pi_div_two,
    show t+(π/2+κ*t)=(t+κ*t)+π/2 by ring,cos_add_pi_div_two,sin_sub,sin_add]
  ring

/-- Exact fixed-target rotation at angle increment t²w; both remainders
are regular at t=0, including at the two endpoint flips. -/
theorem fixed_target_scaled_rotation {x y v k κ a t : ℝ} (ht : t≠0)
    (along : longitudinal x y v=a/t)
    (across : transverse x y v=coneLeftCos k κ t-coneRightCos k κ t) (w : ℝ) :
    transverse x y (v+t^2*w/2)=t*scaledWidth k κ a t w ∧
    longitudinal x y (v+t^2*w/2)=a/t+t^3*driftRemainder k κ a t w := by
  let r := t^2*w/2
  have B : transverse x y (v+r)=transverse x y v*cos r-longitudinal x y v*sin r := by
    unfold longitudinal transverse; rw [cos_add,sin_add]; ring
  have A : longitudinal x y (v+r)=longitudinal x y v*cos r+transverse x y v*sin r := by
    unfold longitudinal transverse; rw [cos_add,sin_add]; ring
  rw [along,across,central_width,sine_as_sinc t,sine_as_sinc r] at A B
  constructor
  · rw [B]; unfold scaledWidth; dsimp only [r]; field_simp [ht]
  · have half : cos r=1-2*((t^2*w/4)*sinc (t^2*w/4))^2 := by
      rw [←sine_as_sinc,show r=2*(t^2*w/4) by dsimp [r]; ring,cos_two_mul_eq_one_sub]
    rw [A,half]; unfold driftRemainder; dsimp only [r]; field_simp [ht]; ring

/-- The extension of the physical width agrees with the denominator in
the limiting circle profile. The longitudinal error is uniformly cubic
in the angular scale on bounded families of k,a,w. -/
theorem scaled_rotation_bounds (k κ a t w : ℝ) :
    scaledWidth k κ a 0 w=circleWidth k a w ∧
    |t^3*driftRemainder k κ a t w|≤|t|^3 * (|a| * (w^2/8)+|k| * |w|) := by
  constructor
  · simp [scaledWidth,circleWidth]; ring
  · have h (r : ℝ) : |sinc r|≤1 := abs_sinc_le_one r
    have sc : |sinc (t^2*w/4)|^2≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (h (t^2*w/4)) 2
    have c := abs_cos_le_one (κ*t)
    unfold driftRemainder
    rw [abs_mul,abs_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg t) 3)
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_neg,abs_pow,abs_div,show |(8:ℝ)|=8 by norm_num,sq_abs]
    rw [sq_abs] at sc
    apply add_le_add
    · nlinarith only [mul_le_mul_of_nonneg_left sc (show 0≤|a| * (w^2/8) by positivity)]
    · calc
        _ ≤ |k| * |w| * 1 * 1 * 1 := by gcongr <;> exact h _
        _ = _ := by ring

end DoubleFlip
