import SE2Conjugate.Construction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- A square bounds the heading contribution by the modulus alone. -/
theorem angular_heading_cap {m w : ℝ} (hw : 0<w)
    (floor : w^2/(1+w^2)<m) (top : m<1) :
    w*sqrt (m-w^2/(1+w^2)) ≤ 1-sqrt (1-m) := by
  let r := sqrt (1-m)
  let t := sqrt (m-w^2/(1+w^2))
  have wp : 0<1+w^2 := by positivity
  have mp := (div_pos (sq_pos_of_pos hw) wp).trans floor
  have rr : r^2=1-m := sq_sqrt (sub_pos.mpr top).le
  have tt : t^2=m-w^2/(1+w^2) := sq_sqrt (sub_pos.mpr floor).le
  have rl : r<1 := by dsimp [r]; simpa using sqrt_lt_sqrt (sub_pos.mpr top).le (show 1-m<1 by linarith)
  have identity : (1+w^2)*((1-r)^2-(w*t)^2)=((1+w^2)*r-1)^2 := by
    have H : t^2*(1+w^2)=m*(1+w^2)-w^2 := by rw [tt];field_simp
    linear_combination -(1+w^2)*w^2*rr - w^2*H
  have bound : 0≤(1-r)^2-(w*t)^2 := nonneg_of_mul_nonneg_right (identity ▸ sq_nonneg _) wp
  have order : w*t≤1-r := (sq_le_sq₀ (mul_nonneg hw.le (sqrt_nonneg _)) (sub_pos.mpr rl).le).mp (by linarith only [bound])
  exact order

/-- Dropping the reciprocal speed from the drift integrand gives a
lower bound from the first sine moment. -/
theorem angular_first_moment {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    m*(π/4)≤K (sqrt m)-secondIntegral (sqrt m) (π/2) := by
  let k := sqrt m
  have sk : 0<k := sqrt_pos.mpr hm.1
  have sl : k<1 := by simpa [k] using sqrt_lt_sqrt hm.1.le hm.2
  have left : Continuous (fun t : ℝ => m*sin t^2) := continuous_const.mul (continuous_sin.pow 2)
  have right := (weight_continuous k sk sl).sub (speed_continuous k)
  have H := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (show (0:ℝ)≤π/2 by positivity)
    (left.intervalIntegrable _ _) (right.intervalIntegrable _ _) (fun t _ => by
      change m*sin t^2 ≤ 1/speed k t-speed k t
      have dp := speed_pos k sk sl t
      have ds : speed k t ^2=1-m*sin t^2 := by
        change (sqrt (1-k^2*sin t^2))^2=_
        rw [sq_sqrt (radicand_pos k sk sl t).le,show k^2=m from sq_sqrt hm.1.le]
      rw [le_sub_iff_add_le,le_div_iff₀ dp]
      nlinarith only [ds,mul_le_mul_of_nonneg_left (speed_le_one k t) (mul_nonneg hm.1.le (sq_nonneg (sin t)))])
  simp only [Pi.sub_apply] at H
  rw [intervalIntegral.integral_const_mul,integral_sin_sq,
    intervalIntegral.integral_sub ((weight_continuous k sk sl).intervalIntegrable _ _) ((speed_continuous k).intervalIntegrable _ _)] at H
  change m * _ ≤ K k - secondIntegral k (π/2) at H
  simpa only [sin_zero,cos_pi_div_two,zero_mul,mul_zero,sub_zero,zero_add,div_div,
    show (2:ℝ)*2=4 by norm_num] using H

/-- For positive periods the first moment already puts the boundary
strictly above the heading, for every admissible modulus. -/
theorem angular_positive_period_gap {n : ℕ} (hn : 0<n) {m w : ℝ} (hw : 0<w)
    (floor : w^2/(1+w^2)<m) (top : m<1) :
    w*sqrt (m-w^2/(1+w^2)) < (2*(n:ℝ)+1)*(K (sqrt m)-secondIntegral (sqrt m) (π/2)) := by
  have mp := (div_pos (sq_pos_of_pos hw) (by positivity : 0<1+w^2)).trans floor
  have H := angular_heading_cap hw floor top
  have r := sqrt_nonneg (1-m)
  have rr := sq_sqrt (sub_pos.mpr top).le
  have rl : sqrt (1-m)<1 := by simpa using sqrt_lt_sqrt (sub_pos.mpr top).le (show 1-m<1 by linarith)
  have cap : w*sqrt (m-w^2/(1+w^2))≤m := by nlinarith [mul_nonneg r (sub_pos.mpr rl).le]
  have low := angular_first_moment ⟨mp,top⟩
  have small : m/2<K (sqrt m)-secondIntegral (sqrt m) (π/2) := by nlinarith [mul_pos mp (show 0<π-2 by linarith [pi_gt_three])]
  have gp : 0<K (sqrt m)-secondIntegral (sqrt m) (π/2) := by linarith
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  nlinarith only [cap,small,gp,mul_le_mul_of_nonneg_right n1 gp.le]
end JacobiConcrete.HalfTurn
