import SE2Conjugate.ResidualDriftSeries

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real

/-- Quartic Wallis truncation with an explicit one-sided remainder.
The numerator in the error term is the last Wallis weight times x^5. -/
theorem corner_inv_speed_quartic {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    invSpeedSum 4 x ≤ 1 / sqrt (1-x) ∧
    1 / sqrt (1-x) ≤ invSpeedSum 4 x + 35*x^5/(128*(1-x)) := by
  refine ⟨partial_inv_speed_lower 4 hx h, ?_⟩
  let p := 1-x/2-x^2/8-x^3/16-5*x^4/128
  have pos : 0 < 1-x := sub_pos.mpr h
  have hp : 0 ≤ p := by
    have e : p = (1-x)*(1+x/2+3*x^2/8+5*x^3/16+35*x^4/128)+35*x^5/128 := by
      dsimp [p]; ring
    rw [e]; positivity
  have square : 0 ≤ p^2-(1-x) := by
    have e : p^2-(1-x) = x^5*(896+224*x+80*x^2+25*x^3)/16384 := by
      dsimp [p]; ring
    rw [e]; positivity
  have root : sqrt (1-x) ≤ p := by nlinarith [sq_sqrt pos.le, sqrt_nonneg (1-x)]
  have hs := sqrt_pos.mpr pos
  have hi : 1 / sqrt (1-x) = sqrt (1-x)/(1-x) := by
    field_simp [hs.ne', pos.ne']; nlinarith [sq_sqrt pos.le]
  rw [hi]
  apply (div_le_iff₀ pos).mpr
  apply root.trans_eq
  norm_num [p, invSpeedSum, wallisWeight]
  field_simp [pos.ne']
  ring

open JacobiConcrete

private theorem sine_moment (n : ℕ) :
    (∫ t in (0:ℝ)..π/2, sin t^(2*n))=π/2*wallisWeight n := by
  induction n with
  | zero => simp [wallisWeight]
  | succ n ih =>
    rw [Nat.mul_succ,integral_sin_pow,ih]
    simp only [sin_zero,zero_pow (Nat.succ_ne_zero _),zero_mul,cos_pi_div_two,mul_zero,
      sub_zero,zero_div,zero_add,wallisWeight,Nat.cast_mul,Nat.cast_ofNat]
    ring

private def energyPoly (x : ℝ) := 1-x/2-x^2/8-x^3/16-5*x^4/128

private theorem energy_point {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    energyPoly x - 35*x^5/128 ≤ sqrt (1-x) ∧ sqrt (1-x) ≤ energyPoly x := by
  obtain ⟨hl,hu⟩ := corner_inv_speed_quartic hx h
  have pos := sub_pos.mpr h
  have id : (1 / sqrt (1-x))*(1-x) = sqrt (1-x) := by
    field_simp [(sqrt_pos.mpr pos).ne']; nlinarith [sq_sqrt pos.le]
  have low := mul_le_mul_of_nonneg_right hl pos.le
  have high := mul_le_mul_of_nonneg_right hu pos.le
  rw [id] at low high
  constructor
  · apply le_trans _ low
    norm_num [energyPoly,invSpeedSum,wallisWeight]; ring_nf; rfl
  · apply le_trans high
    apply le_of_eq
    norm_num [energyPoly,invSpeedSum,wallisWeight]
    field_simp [pos.ne']; ring

/-- Upper quartic approximation for the complete elliptic integral of the second kind,
with the parameter m equal to the squared modulus. -/
def cornerEnergyQuartic (m : ℝ) :=
  π/2*(1-m/4-3*m^2/64-5*m^3/256-175*m^4/16384)

theorem corner_complete_energy_bounds {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    cornerEnergyQuartic m - (π/2)*(35*m^5/128) ≤ Floquet.E (sqrt m) ∧
    Floquet.E (sqrt m) ≤ cornerEnergyQuartic m := by
  let f := fun t : ℝ => m*sin t^2
  have bound (t : ℝ) : 0 ≤ f t ∧ f t ≤ m :=
    ⟨mul_nonneg hm.le (sq_nonneg _), mul_le_of_le_one_right hm.le (sin_sq_le_one t)⟩
  have sp (t : ℝ) : speed (sqrt m) t = sqrt (1-f t) := by
    unfold speed f; rw [sq_sqrt hm.le]
  have C : Continuous (fun t => energyPoly (f t)) := by unfold energyPoly f; fun_prop
  have mom (n : ℕ) :
      (∫ t in (0:ℝ)..π/2, (f t)^n) = m^n*(π/2*wallisWeight n) := by
    simp only [f,mul_pow,←pow_mul,intervalIntegral.integral_const_mul,sine_moment]
  have integral : (∫ t in (0:ℝ)..π/2, energyPoly (f t)) = cornerEnergyQuartic m := by
    have Cf : Continuous f := by unfold f; fun_prop
    have sc (n : ℕ) : Continuous (fun t => (f t)^n) := by unfold f; fun_prop
    simp only [energyPoly]
    repeat rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
    rw [show (∫ t in (0:ℝ)..π/2, f t) = m^1*(π/2*wallisWeight 1) by simpa using mom 1,
      mom 2,mom 3,mom 4]
    norm_num [cornerEnergyQuartic,wallisWeight]; ring
  have nonneg : (0:ℝ) ≤ π/2 := by positivity
  have Csp := speed_continuous (sqrt m)
  have lower := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) nonneg
    ((C.sub (continuous_const (y:=35*m^5/128))).intervalIntegrable _ _)
    (Csp.intervalIntegrable _ _) (fun t _ => by
      rw [sp]; obtain ⟨a,b⟩ := bound t
      have := (energy_point a (b.trans_lt hm1)).1
      change energyPoly (f t) - 35*m^5/128 ≤ _
      linarith [pow_le_pow_left₀ a b 5])
  have upper := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) nonneg
    (Csp.intervalIntegrable _ _) (C.intervalIntegrable _ _) (fun t _ => by
      rw [sp]; obtain ⟨a,b⟩ := bound t; exact (energy_point a (b.trans_lt hm1)).2)
  change (∫ t in (0:ℝ)..π/2, energyPoly (f t)-35*m^5/128) ≤ _ at lower
  rw [intervalIntegral.integral_sub (C.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral, intervalIntegral.integral_const,sub_zero,smul_eq_mul] at lower
  rw [integral] at upper
  exact ⟨lower,upper⟩

private def driftPoly (x : ℝ) := x+x^2/2+3*x^3/8+5*x^4/16

/-- Quartic drift enclosure for the period translation used by the corner test. -/
theorem corner_complete_drift_bounds {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    2*π*driftSum 3 m ≤ Seam.cellDrift m ∧
    Seam.cellDrift m ≤ 2*π*(driftSum 3 m + 35*m^5/(128*(1-m))) := by
  refine ⟨finite_drift_lower 3 ⟨hm,hm1⟩, ?_⟩
  let k := sqrt m
  have sq : k^2=m := sq_sqrt hm.le
  have kp : 0<k := sqrt_pos.mpr hm
  have kl : k<1 := by nlinarith [sq]
  let f := fun t : ℝ => m*sin t^2
  have Cf : Continuous f := by unfold f; fun_prop
  have C : Continuous (fun t => driftPoly (f t)) := by unfold driftPoly; fun_prop
  let R := 35*m^5/(128*(1-m))
  have bd (t : ℝ) : weight k t-speed k t ≤ driftPoly (f t)+R := by
    let x := f t
    have hx : 0≤x := mul_nonneg hm.le (sq_nonneg _)
    have xm : x≤m := mul_le_of_le_one_right hm.le (sin_sq_le_one t)
    have pos := sub_pos.mpr (xm.trans_lt hm1)
    have D := speed_pos k kp kl t
    have sp : speed k t = sqrt (1-x) := by unfold speed; rw [sq]
    have identity : weight k t-speed k t = x*(1/sqrt (1-x)) := by
      change 1/speed k t-speed k t=_
      rw [sp]; field_simp [(sqrt_pos.mpr pos).ne']; nlinarith [sq_sqrt pos.le]
    rw [identity]
    have upper := mul_le_mul_of_nonneg_left (corner_inv_speed_quartic hx (xm.trans_lt hm1)).2 hx
    apply upper.trans
    have e : x*(invSpeedSum 4 x + 35*x^5/(128*(1-x))) =
        driftPoly x+35*x^5/(128*(1-x)) := by
      norm_num [driftPoly,invSpeedSum,wallisWeight]; field_simp [pos.ne']; ring
    rw [e]; apply add_le_add_right
    apply div_le_div₀ (by positivity) (by linarith [pow_le_pow_left₀ hx xm 5]) (mul_pos (by norm_num) (sub_pos.mpr hm1)) (by linarith)
  have mom (n : ℕ) :
      (∫ t in (0:ℝ)..π/2, (f t)^n) = m^n*(π/2*wallisWeight n) := by
    simp only [f,mul_pow,←pow_mul,intervalIntegral.integral_const_mul,sine_moment]
  have integral : (∫ t in (0:ℝ)..π/2, driftPoly (f t)) = π/2*driftSum 3 m := by
    simp only [driftPoly]
    repeat rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_div,intervalIntegral.integral_const_mul]
    rw [show (∫ t in (0:ℝ)..π/2, f t) = m^1*(π/2*wallisWeight 1) by simpa using mom 1,
      mom 2,mom 3,mom 4]
    norm_num [driftSum,wallisWeight]; ring
  have Cw := weight_continuous k kp kl
  have Cs := speed_continuous k
  have H := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (show (0:ℝ)≤π/2 by positivity)
    ((Cw.sub Cs).intervalIntegrable _ _) ((C.add (continuous_const (y:=R))).intervalIntegrable _ _) (fun t _ => bd t)
  change (∫ t in (0:ℝ)..π/2, weight k t-speed k t) ≤ ∫ t in (0:ℝ)..π/2, driftPoly (f t)+R at H
  rw [intervalIntegral.integral_sub (Cw.intervalIntegrable _ _) (Cs.intervalIntegrable _ _),
    intervalIntegral.integral_add (C.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
  change K k - Floquet.E k ≤ _ at H
  change 4*(K k - Floquet.E k) ≤ 2*π*(driftSum 3 m+R)
  linarith only [H]

/-- The expanded coefficients used in the interval replay. -/
theorem corner_drift_quartic_coefficients (m : ℝ) :
    driftSum 3 m = m/2 + 3*m^2/16 + 15*m^3/128 + 175*m^4/2048 := by
  norm_num [driftSum,wallisWeight]; ring

end SE2Inverse.Trial.Chart
