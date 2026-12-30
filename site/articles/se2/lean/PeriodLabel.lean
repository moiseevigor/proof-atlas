import SE2Conjugate.PeriodAction

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- At fixed squared modulus and amplitude, the clock minus the two endpoint
coordinates paired with their momenta has derivative equal to the period action. -/
theorem period_label_variation {m a w : ℝ} (hm : m ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Ioo (0:ℝ) (π/2)) (hw : 0 < w)
    (inside : w * speed (sqrt m) a / (sqrt m * sin a) < 1) (ν : ℝ) :
    let k := sqrt m
    let d := speed k a
    let h := w*d/(k*sin a)
    let z := sqrt (1-h^2)
    let D := sqrt (1-m*z^2)
    let q := fun n : ℝ => 2*n*(K k-E k)+firstIntegral k a-secondIntegral k a
    let U := fun n => q n*D/d
    let V := fun n => k*z*(cos a*q n+d*sin a)/d
    let T := fun n : ℝ => 2*k*(2*n*K k+firstIntegral k a)
    let u := 2*D/(k*d*(1+w^2))
    let v := 2*z*cos a/(d*(1+w^2))
    HasDerivAt (fun n => T n-u*U n-v*V n) (periodAction m) ν := by
  extract_lets k d h z D q U V T u v
  have kp : 0<k := sqrt_pos.mpr hm.1
  have sq : k^2=m := sq_sqrt hm.1.le
  have kl : k<1 := by nlinarith [hm.2]
  have dp : 0<d := speed_pos k kp kl a
  have ds : d^2=1-m*sin a^2 := by rw [←sq]; exact speed_sq k a kp kl
  have sp : 0<sin a := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have hp : 0<h := div_pos (mul_pos hw dp) (mul_pos kp sp)
  have zs : z^2=1-h^2 := sq_sqrt (by change h<1 at inside; nlinarith)
  have Ds : D^2=1-m*z^2 := sq_sqrt (by nlinarith [hm.1,hm.2,mul_nonneg hm.1.le (sq_nonneg h)])
  have he : h*(k*sin a)=w*d := div_mul_cancel₀ _ (mul_pos kp sp).ne'
  have trig := sin_sq_add_cos_sq a
  have ident : D^2+k^2*z^2*cos a^2=d^2*(1+w^2) := by
    calc D^2+k^2*z^2*cos a^2 = 1-k^2*z^2*sin a^2 := by rw [Ds,←sq]; linear_combination k^2*z^2*trig
         _ = d^2+(h*(k*sin a))^2 := by rw [zs,ds,←sq]; ring
         _ = d^2*(1+w^2) := by rw [he]; ring
  have N := hasDerivAt_id' ν
  have Q := (((N.const_mul 2).mul_const (K k-E k)).add_const (firstIntegral k a)).sub_const (secondIntegral k a)
  have Ud := ((Q.mul_const D).div_const d).const_mul u
  have Vd := ((((Q.const_mul (cos a)).add_const (d*sin a)).const_mul (k*z)).div_const d).const_mul v
  have Td := (((N.const_mul 2).mul_const (K k)).add_const (firstIntegral k a)).const_mul (2*k)
  apply ((Td.sub Ud).sub Vd).congr_deriv
  change _ = 4*(E k-(1-m)*K k)/k
  dsimp only [u,v]
  have wp : 1+w^2 ≠ 0 := by positivity
  field_simp [kp.ne',dp.ne',wp]
  rw [←sq]
  ring_nf at ident ⊢
  linear_combination (4 * (E k - K k)) * ident

/-- The clock gap on an interval once the branch clock derivative is identified.
The derivative hypothesis is needed throughout the interval. -/
theorem period_branch_clock_gap {left right : ℝ} (order : left < right)
    {m clock : ℝ → ℝ} (continuous : ContinuousOn m (Icc left right))
    (domain : ∀ t ∈ Icc left right, m t ∈ Ioo (0:ℝ) 1)
    (rate : ∀ t ∈ Icc left right, HasDerivAt clock (periodAction (m t)) t) :
    clock right-clock left = ∫ t in left..right, periodAction (m t) ∧
    0 < clock right-clock left ∧ clock right-clock left < 4*(right-left) := by
  let f := fun t => periodAction (m t)
  have C : ContinuousOn f (Icc left right) := fun t ht =>
    (periodAction_rate (domain t ht)).continuousAt.comp_continuousWithinAt (continuous t ht)
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=left) (b:=right)
    (fun t ht => rate t (by rwa [uIcc_of_le order.le] at ht))
    (C.intervalIntegrable_of_Icc order.le)
  have pos := intervalIntegral.integral_pos order C
    (fun t ht => (periodAction_bounds (domain t ⟨ht.1.le,ht.2⟩)).1.le)
    ⟨left,⟨le_rfl,order.le⟩,(periodAction_bounds (domain left ⟨le_rfl,order.le⟩)).1⟩
  have upper := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    order C (continuousOn_const (c:=(4:ℝ))) (fun t ht => (periodAction_bounds (domain t ⟨ht.1.le,ht.2⟩)).2.le)
    ⟨left,⟨le_rfl,order.le⟩,(periodAction_bounds (domain left ⟨le_rfl,order.le⟩)).2⟩
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at upper
  exact ⟨eqn.symm,eqn ▸ pos,eqn ▸ upper⟩

end JacobiConcrete.HalfTurn
