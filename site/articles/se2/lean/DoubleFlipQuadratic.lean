import SE2Conjugate.DoubleFlipCosines
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

noncomputable section
namespace DoubleFlip
open Real Set

/-- Smoothly normalized signed endpoint cosines (divided by k t). -/
def leftRate (κ t : ℝ) := (1-κ)*sinc ((1-κ)*t)
def rightRate (κ t : ℝ) := -(1+κ)*sinc ((1+κ)*t)

/-- Endpoint sine times speed, divided by k, on the two amplitude lifts. -/
def sineSpeed (m w : ℝ) := cos w*sqrt (1-m*cos w^2)
def leftS (m κ t : ℝ) := -sineSpeed m ((1-κ)*t)
def rightS (m κ t : ℝ) := sineSpeed m ((1+κ)*t)

def chiRate (κ t : ℝ) := leftRate κ t*rightRate κ t
def gammaRate (m κ t : ℝ) := rightRate κ t*leftS m κ t-leftRate κ t*rightS m κ t
def lambdaRate (m κ t : ℝ) := 2*(1-m)+t^2*chiRate κ t*
    (4*m-2-m*t^2*((leftRate κ t)^2+(rightRate κ t)^2))-2*leftS m κ t*rightS m κ t

/-- Coefficients in increasing powers of the scaled drift. U is the
elliptic residual and β the complete-period ratio. -/
def criticalCoefficients (m κ β U t : ℝ) : Fin 3 → ℝ :=
  ![lambdaRate m κ t+t*gammaRate m κ t*U,
    (β-1)*gammaRate m κ t-t*chiRate κ t*U, -β*chiRate κ t]

theorem critical_coefficients_at_zero {m : ℝ} (hm : m≤1) (κ β U : ℝ) :
    criticalCoefficients m κ β U 0 =
      ![4*(1-m),2*sqrt (1-m)*κ*(β-1),β*(1-κ^2)] := by
  funext i
  fin_cases i <;> simp [criticalCoefficients,lambdaRate,gammaRate,chiRate,leftS,rightS,
    sineSpeed,leftRate,rightRate,Real.sinc_zero] <;> nlinarith [sq_sqrt (sub_nonneg.mpr hm)]

private theorem sinc_times (u : ℝ) : u*sinc u=sin u := by
  by_cases h : u=0
  · simp [h]
  · rw [sinc_of_ne_zero h]; field_simp

theorem physical_cosine_rates (k κ t : ℝ) :
    coneLeftCos k κ t=k*t*leftRate κ t ∧ coneRightCos k κ t=k*t*rightRate κ t := by
  unfold coneLeftCos coneRightCos leftRate rightRate
  rw [show t-(π/2+κ*t)=(1-κ)*t-π/2 by ring,cos_sub_pi_div_two,
      show t+(π/2+κ*t)=(1+κ)*t+π/2 by ring,cos_add_pi_div_two,
      ←sinc_times ((1-κ)*t),←sinc_times ((1+κ)*t)]
  constructor <;> ring

/-- Equality with the circle numerator λ−Aγ−(χA−γ)(βA+U),
without division by either endpoint cosine. -/
theorem critical_numerator_polynomial {k t : ℝ} (hk : k≠0) (ht : t≠0) (κ β U a : ℝ) :
    let m := k^2
    let c₀ := coneLeftCos k κ t
    let c₁ := coneRightCos k κ t
    let s₀ := k*leftS m κ t
    let s₁ := k*rightS m κ t
    let χ := c₀*c₁
    let γ := c₁*s₀-c₀*s₁
    let lam := 2*m*(1-m)+χ*(4*m-2-c₀^2-c₁^2)-2*s₀*s₁
    let C := criticalCoefficients m κ β U t
    (lam-a/t*γ-(χ*(a/t)-γ)*(β*(a/t)+U))/m=C 0+C 1*a+C 2*a^2 := by
  dsimp only
  rw [(physical_cosine_rates k κ t).1,(physical_cosine_rates k κ t).2]
  simp only [criticalCoefficients,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    lambdaRate,gammaRate,chiRate]
  field_simp [hk,ht]; ring

/-- The normalized coefficients extend jointly through zero angle and
both endpoint flips. The residual only needs to be continuous. -/
theorem critical_coefficients_continuousAt {X : Type*} [TopologicalSpace X] {z : X}
    {m κ β U t : X → ℝ} (hm : ContinuousAt m z) (hk : ContinuousAt κ z)
    (hb : ContinuousAt β z) (hu : ContinuousAt U z) (ht : ContinuousAt t z) :
    ContinuousAt (fun x => criticalCoefficients (m x) (κ x) (β x) (U x) (t x)) z := by
  have lp : ContinuousAt (fun x => leftRate (κ x) (t x)) z := by
    unfold leftRate
    exact (continuousAt_const.sub hk).mul (continuous_sinc.continuousAt.comp ((continuousAt_const.sub hk).mul ht))
  have rp : ContinuousAt (fun x => rightRate (κ x) (t x)) z := by
    unfold rightRate
    exact (continuousAt_const.add hk).neg.mul (continuous_sinc.continuousAt.comp ((continuousAt_const.add hk).mul ht))
  have ls : ContinuousAt (fun x => leftS (m x) (κ x) (t x)) z := by unfold leftS sineSpeed; fun_prop
  have rs : ContinuousAt (fun x => rightS (m x) (κ x) (t x)) z := by unfold rightS sineSpeed; fun_prop
  have ch : ContinuousAt (fun x => chiRate (κ x) (t x)) z := lp.mul rp
  have ga : ContinuousAt (fun x => gammaRate (m x) (κ x) (t x)) z := (rp.mul ls).sub (lp.mul rs)
  have la : ContinuousAt (fun x => lambdaRate (m x) (κ x) (t x)) z := by unfold lambdaRate; fun_prop
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp only [criticalCoefficients] <;> fun_prop

end DoubleFlip
