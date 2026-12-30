import SE2Conjugate.OscillatingJacobianSign

noncomputable section
namespace JacobiConcrete.Winding
open Real Set AmplitudeChart

theorem zero_cell_drift_rate {A k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hA : 0<A) (small : A<π/2) :
    HasDerivAt (seamDrift A) ((∫ t in (0:ℝ)..A, weightModulus k t)/k) k ∧
      0 < (∫ t in (0:ℝ)..A, weightModulus k t)/k := by
  have f := hasDerivAt_firstIntegral_modulus_integral k A hk.1 hk.2
  have g := hasDerivAt_secondIntegral_modulus k A hk.1 hk.2
  constructor
  · apply (((f.sub g).div (hasDerivAt_id' k) hk.1.ne')).congr_deriv
    simp only [Pi.sub_apply,secondModulusPrimitive]
    field_simp [hk.1.ne']; ring
  · apply div_pos _ hk.1
    apply intervalIntegral.integral_pos hA (weightModulus_continuous k hk.1 hk.2).continuousOn
    · intro t _;exact div_nonneg (mul_nonneg hk.1.le (sq_nonneg _)) (pow_nonneg (speed_pos k hk.1 hk.2 t).le _)
    · have sn := sin_pos_of_pos_of_lt_pi hA (by linarith [pi_pos])
      exact ⟨A,⟨hA.le,le_rfl⟩,div_pos (mul_pos hk.1 (sq_pos_of_pos sn)) (pow_pos (speed_pos k hk.1 hk.2 _) _)⟩

/-- Every midpoint has negative determinant in the oscillating amplitude
chart before the first quarter period. -/
theorem zero_cell_jacobian_neg (σ k A η : ℝ) (hk : k∈Ioo (0:ℝ) 1)
    (hA : 0<A) (small : A<π/2) (hs : σ^2=1) :
    (jacobian (oscillatingAmplitudeChart σ) ![A,η,k]).det < 0 := by
  have cospos := cos_pos_of_mem_Ioo (show A∈Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],small⟩)
  have ca := cospos.ne'
  let H := seamDrift A k
  let I := (∫ t in (0:ℝ)..A, weightModulus k t)/k
  let s := sin A
  let c := cos A
  let d := speed k A
  have dpos : 0<d := speed_pos k hk.1 hk.2 A
  have circ : s^2+c^2=1 := sin_sq_add_cos_sq A
  have ds : d^2=1-k^2*s^2 := speed_sq k A hk.1 hk.2
  have ppos := firstIntegral_strictMono k hk.1 hk.2 hA
  rw [firstIntegral_zero] at ppos
  have qpos := (full k hk.1 hk.2).toJacobiInit.q_pos ppos
  change 0<firstIntegral k A-secondIntegral k (amplitude k hk.1 hk.2 (firstIntegral k A)) at qpos
  rw [amplitude_integral] at qpos
  have hpos : 0<H := div_pos qpos hk.1
  have rate := zero_cell_drift_rate hk hA small
  have dj : deriv (fun v => seamDrift A v / cos A) k=I/c := (rate.1.div_const _).deriv
  have spos : 0<s := sin_pos_of_pos_of_lt_pi hA (by linarith [pi_pos])
  have f : 0<k*c*s+d*H := add_pos (mul_pos (mul_pos hk.1 cospos) spos) (mul_pos dpos hpos)
  have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have angular : 0<s*c+(1-k^2)*d*I :=
    add_pos (mul_pos spos cospos) (mul_pos (mul_pos delta dpos) rate.2)
  have eqs (t : ℝ) := oscillating_jacobian_quadratic k A t σ hk ca hs
  let J := fun t => (jacobian (oscillatingAmplitudeChart σ) ![A,t,k]).det
  have cn : c≠0 := ca
  have c4 : 0<c^4 := by positivity
  have clear (t : ℝ) :
      let u := H/c
      let v := k*s+d*u
      let a := k*s^2/(d*c)+u*(s/c)
      let b := k*c+(-k^2*s*c/d)*u+d*a
      let l := s+(-k*s^2/d)*u+d*(I/c)
      let x := sin t^2
      speed k t*J t = -(1/c^2)*(1-k^2*x)*(u*l*x+(I/c)*v*(1-x))+
        (s/c)*k^2*x*(1-x)*(a*l-(I/c)*b)-(s/c)*k*x*(a*v*(1-x)+u*b*x) := by
    have e := eqs t
    dsimp only at e
    dsimp only
    rw [←dj]
    simp only [tan_eq_sin_div_cos] at e
    exact e
  apply oscillating_jacobian_neg_of_seams _ _ _ _ hk ca hs
  · have e := clear 0
    simp only [sin_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      show speed k 0=1 by simp [speed],one_mul,mul_zero,zero_mul,sub_zero,mul_one,add_zero,zero_add] at e
    change J 0<0
    rw [e]
    have eq : -(1/c^2)*(I/c*(k*s+d*(H/c))) = -(I*(k*c*s+d*H))/c^4 := by field_simp [cn]
    linarith only [eq,div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos rate.2 f)) c4]
  · have e := clear (π/2)
    simp only [sin_pi_div_two,one_pow,mul_one,sub_self,mul_zero,zero_mul,zero_add,add_zero] at e
    have eq : speed k (π/2)*J (π/2) = -(H*(s*c+(1-k^2)*d*I))/c^4 := by
      rw [e]
      field_simp [cn,dpos.ne']
      grind only
    exact neg_of_mul_neg_right (eq.trans_lt (div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hpos angular))
      c4)) (speed_pos k hk.1 hk.2 _).le

/-- The two amplitude ranges cover every positive half-time where the
finite-heading amplitude chart is defined, including all midpoint phases. -/
theorem oscillating_all_cells_jacobian_neg (σ k A η : ℝ) (hk : k∈Ioo (0:ℝ) 1)
    (hA : 0<A) (ca : cos A≠0) (hs : σ^2=1) :
    (jacobian (oscillatingAmplitudeChart σ) ![A,η,k]).det < 0 := by
  rcases lt_or_ge A (π/2) with small|large
  · exact zero_cell_jacobian_neg σ k A η hk hA small hs
  · exact oscillating_jacobian_neg σ k A η hk large ca hs

end JacobiConcrete.Winding
