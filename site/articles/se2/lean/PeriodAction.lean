import SE2Conjugate.HalfTurnSpectrum

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- Period action in the manuscript parameter m = k². -/
def periodAction (m : ℝ) :=
  4*(E (sqrt m)-(1-m)*K (sqrt m))/sqrt m

theorem periodAction_rate {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    HasDerivAt periodAction (2*(K (sqrt m)-E (sqrt m))/(sqrt m)^3) m := by
  let k := sqrt m
  have sq : k^2=m := sq_sqrt hm.1.le
  have kp : 0<k := sqrt_pos.mpr hm.1
  have hk : k ∈ Ioo (0:ℝ) 1 := ⟨kp,by nlinarith [hm.2]⟩
  have nonzero : 1-k^2 ≠ 0 := by linarith [hm.2]
  obtain ⟨_,KD,ED⟩ := modulus_rates hk
  have S := (hasDerivAt_id' m).sqrt hm.1.ne'
  have D := (((ED.comp m S).sub (((hasDerivAt_id' m).const_sub 1).mul (KD.comp m S))).const_mul 4).div S kp.ne'
  apply D.congr_deriv
  simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply]
  rw [show sqrt m = k from rfl]
  unfold H slope
  rw [←sq]
  field_simp [kp.ne',nonzero]
  ring

theorem periodAction_strictMono : StrictMonoOn periodAction (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun m hm => (periodAction_rate hm).continuousAt.continuousWithinAt
  · intro m hm
    have h := interior_subset hm
    rw [(periodAction_rate h).deriv]
    have kp := sqrt_pos.mpr h.1
    have sq := sq_sqrt h.1.le
    have kl : sqrt m < 1 := by nlinarith [h.2]
    have gap := (full (sqrt m) kp kl).E_lt_K
    rw [full_E,full_K] at gap
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr gap)) (pow_pos kp _)

theorem periodAction_integral {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    periodAction m = 4*∫ t in (0:ℝ)..π/2, sqrt m*cos t^2/speed (sqrt m) t := by
  let k := sqrt m
  have sq : k^2=m := sq_sqrt hm.1.le
  have kp : 0<k := sqrt_pos.mpr hm.1
  have kl : k<1 := by nlinarith [hm.2]
  have id (t : ℝ) : k*cos t^2/speed k t =
      (speed k t-(1-m)*weight k t)/k := by
    have d := speed_sq k t kp kl
    rw [sq] at d
    unfold weight
    field_simp [(speed_pos k kp kl t).ne',kp.ne']
    nlinarith [sin_sq_add_cos_sq t,congrArg (· * cos t^2) sq,
      congrArg (fun z : ℝ => m*z) (sin_sq_add_cos_sq t)]
  change _ = 4*∫ t in (0:ℝ)..π/2, k*cos t^2/speed k t
  simp_rw [id]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((speed_continuous k).intervalIntegrable _ _)
    ((Continuous.const_mul (weight_continuous k kp kl) (1-m)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  change 4*(E k-(1-m)*K k)/k = 4*((E k-(1-m)*K k)/k)
  ring

theorem periodAction_bounds {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    0 < periodAction m ∧ periodAction m < 4 := by
  let k := sqrt m
  have sq : k^2=m := sq_sqrt hm.1.le
  have kp : 0<k := sqrt_pos.mpr hm.1
  have kl : k<1 := by nlinarith [hm.2]
  let f := fun t => k*cos t^2/speed k t
  have C : Continuous f := (continuous_const.mul (continuous_cos.pow 2)).div
    (speed_continuous k) (fun t => (speed_pos k kp kl t).ne')
  have b (t : ℝ) : k*cos t < speed k t := by
    have d := speed_sq k t kp kl
    have e := sin_sq_add_cos_sq t
    nlinarith [speed_pos k kp kl t, mul_pos (sub_pos.mpr hm.2) (show (0:ℝ)<1 by norm_num),
      congrArg (fun z : ℝ => k^2*z) e]
  have pos0 : 0 < f 0 := by unfold f; rw [cos_zero,one_pow,mul_one]; exact div_pos kp (speed_pos k kp kl _)
  have integralPos := intervalIntegral.integral_pos (a:=(0:ℝ)) (b:=π/2) (by positivity)
    C.continuousOn (fun t _ => div_nonneg (mul_nonneg kp.le (sq_nonneg _)) (speed_pos k kp kl t).le)
    ⟨0,⟨le_rfl,by positivity⟩,pos0⟩
  have bound := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a:=(0:ℝ)) (b:=π/2) (by positivity) C.continuousOn continuous_cos.continuousOn
    (fun t ht => by
      apply (div_le_iff₀ (speed_pos k kp kl t)).mpr
      have c := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [ht.1,pi_pos],ht.2⟩)
      nlinarith [mul_nonneg c (sub_nonneg.mpr (b t).le)])
    ⟨0,⟨le_rfl,by positivity⟩,by
      apply (div_lt_iff₀ (speed_pos k kp kl 0)).mpr
      simpa using b 0⟩
  rw [integral_cos,sin_pi_div_two,sin_zero,sub_zero] at bound
  rw [periodAction_integral hm]
  change 0<4*(∫ t in (0:ℝ)..π/2, f t) ∧ 4*(∫ t in (0:ℝ)..π/2, f t)<4
  constructor <;> linarith

end JacobiConcrete.HalfTurn
