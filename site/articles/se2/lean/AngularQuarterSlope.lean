import SE2Conjugate.AngularThresholdOrder

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- At the quarter turn both square-root factors contain the same heading scale. -/
theorem angular_quarter_factors {m w : ℝ} (hw : 0<w)
    (floor : w^2/(1+w^2)<m) (top : m<1) :
    let k := sqrt m
    let d := speed k (π/2)
    let z := sqrt (1-(w*d/k)^2)
    let D := sqrt (1-k^2*z^2)
    k*z = sqrt (m-w^2/(1+w^2))*sqrt (1+w^2) ∧ D=d*sqrt (1+w^2) := by
  intro k d z D
  have wp : 0<1+w^2 := by positivity
  have mp := (div_pos (sq_pos_of_pos hw) wp).trans floor
  have kp : 0<k := sqrt_pos.mpr mp
  have kk : k^2=m := sq_sqrt mp.le
  have dd : d=sqrt (1-m) := by simp [d,speed,sin_pi_div_two,kk]
  have dp : 0<d := dd ▸ sqrt_pos.mpr (sub_pos.mpr top)
  have ds : d^2=1-m := dd ▸ sq_sqrt (sub_pos.mpr top).le
  have ff := (div_lt_iff₀ wp).mp floor
  have coef : w^2*d^2<k^2 := by rw [ds,kk];linarith only [ff]
  have rad : 0<1-(w*d/k)^2 := by
    rw [div_pow,mul_pow,sub_pos,div_lt_one (sq_pos_of_pos kp)];exact coef
  have zz : z^2=1-(w*d/k)^2 := sq_sqrt rad.le
  have kz : (k*z)^2=m-w^2*(1-m) := by
    rw [mul_pow,zz,div_pow,mul_pow,ds,kk];field_simp
  have t := sq_sqrt (sub_pos.mpr floor).le
  have h := sq_sqrt wp.le
  have a : (k*z)^2=(sqrt (m-w^2/(1+w^2))*sqrt (1+w^2))^2 := by
    rw [kz,mul_pow,t,h];field_simp;ring
  have b : 1-k^2*z^2=(d*sqrt (1+w^2))^2 := by
    rw [← mul_pow,kz,mul_pow,ds,h];ring
  exact ⟨(sq_eq_sq₀ (mul_nonneg kp.le (sqrt_nonneg _)) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp a,
    by change sqrt (1-k^2*z^2)=_;rw [b,sqrt_sq (mul_nonneg dp.le (sqrt_nonneg _))]⟩

theorem angular_quarter_value (n : ℕ) {m w : ℝ} (hw : 0<w)
    (floor : w^2/(1+w^2)<m) (top : m<1) :
    angularSlope n (sqrt m) (π/2) w =
      (2*(n:ℝ)+1)*(K (sqrt m)-secondIntegral (sqrt m) (π/2))/sqrt (m-w^2/(1+w^2)) := by
  obtain ⟨kz,D⟩ := angular_quarter_factors hw floor top
  have mp := (div_pos (sq_pos_of_pos hw) (by positivity : 0<1+w^2)).trans floor
  have sk := sqrt_pos.mpr mp
  have sl : sqrt m<1 := by simpa using sqrt_lt_sqrt mp.le top
  have dp := speed_pos (sqrt m) sk sl (π/2)
  unfold angularSlope
  simp only [sin_pi_div_two,cos_pi_div_two,mul_one,zero_mul,zero_add]
  rw [kz,D]
  change _*((2*(n:ℝ))*(K (sqrt m)-secondIntegral (sqrt m) (π/2))+(K (sqrt m)-secondIntegral (sqrt m) (π/2)))/_ = _
  field_simp [dp.ne', (sqrt_pos.mpr (show 0<1+w^2 by positivity)).ne', (sqrt_pos.mpr (sub_pos.mpr floor)).ne']
end JacobiConcrete.HalfTurn
