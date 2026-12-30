import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
namespace JacobiConcrete
open Real Set

/-- A cubic factorization transfers the quadratic normalized heading error to
the two-thirds power without differentiating at the singular heading zero. -/
theorem ray_cusp_power_error {h m C : ℝ} (hm : 0 ≤ m) (small : m ≤ 1)
    (hc : 0 ≤ C) (band : h ∈ Icc (1/2:ℝ) 2)
    (err : |h-1-3*m/8| ≤ C*m^2) :
    |h^(2/3:ℝ)-1-m/4| ≤ (C+2*(C+1)^2)*m^2 := by
  let t := h^(1/3:ℝ)
  have hp : 0 ≤ h := by linarith [band.1]
  have tp : 0 ≤ t := rpow_nonneg hp _
  have cube : t^3=h := by rw [←rpow_natCast t 3]; dsimp [t]; rw [←rpow_mul hp]; norm_num
  have sq : h^(2/3:ℝ)=t^2 := by
    rw [←rpow_natCast t 2]; dsimp [t]; rw [←rpow_mul hp]; norm_num
  have top : t ≤ 2 := by
    by_contra! H
    have := pow_lt_pow_left₀ H (by norm_num : (0:ℝ)≤2) (by decide : 3 ≠ 0)
    linarith [band.2]
  have dm : m^2 ≤ m := by nlinarith [mul_nonneg hm (sub_nonneg.mpr small)]
  have he := abs_le.mp err
  have d : |h-1| ≤ (C+1)*m := by
    apply abs_le.mpr
    constructor <;> nlinarith [he.1,he.2,mul_le_mul_of_nonneg_left dm hc]
  have absfac : |h-1| = |t-1| *(t^2+t+1) := by
    rw [←cube,show t^3-1=(t-1)*(t^2+t+1) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^2+t+1)]
  have dt : |t-1| ≤ (C+1)*m := by
    rw [absfac] at d
    nlinarith [mul_nonneg (abs_nonneg (t-1)) (show 0 ≤ t^2+t by positivity)]
  have q : (t-1)^2 ≤ ((C+1)*m)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) dt 2
  have F : 3*(t^2-1-m/4)=2*(h-1-3*m/8)-(t-1)^2*(2*t+1) := by rw [←cube]; ring
  have prod : (t-1)^2*(2*t+1) ≤ ((C+1)*m)^2*5 := by gcongr; linarith
  rw [sq]; apply abs_le.mpr
  constructor <;> nlinarith [he.1,he.2,mul_nonneg hc (sq_nonneg m),mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ 2*t+1 by positivity),sq_nonneg ((C+1)*m)]

/-- Reversion of z=m+m²/4+O(m³), with an explicit cubic bound in z. -/
theorem ray_cusp_inverse_error {m z D : ℝ} (hm : 0 ≤ m) (small : m ≤ 1)
    (hd : 0 ≤ D) (comp : m ≤ 2*z) (cap : z ≤ 2*m)
    (err : |z-m-m^2/4| ≤ D*m^3) :
    |m-z+z^2/4| ≤ 8*(2*D+1)*z^3 := by
  have zp : 0 ≤ z := by linarith
  have e := abs_le.mp err
  have m3 : m^3 ≤ m^2 := by nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr small)]
  have diff : |z-m| ≤ (D+1)*m^2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [e.1,e.2,mul_le_mul_of_nonneg_left m3 hd,sq_nonneg m]
  have ds : |z^2-m^2| ≤ (D+1)*m^2*(3*m) := by
    rw [show z^2-m^2=(z-m)*(z+m) by ring,abs_mul,abs_of_nonneg (add_nonneg zp hm)]
    gcongr; linarith
  have E := abs_le.mp ds
  have trans := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm comp 3) (show 0 ≤ 2*D+1 by positivity)
  apply abs_le.mpr
  constructor <;> nlinarith [e.1,e.2,E.1,E.2,pow_nonneg hm 3,mul_nonneg hd (pow_nonneg hm 3)]
end JacobiConcrete
