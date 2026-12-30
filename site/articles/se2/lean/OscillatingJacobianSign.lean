import SE2Conjugate.OscillatingJacobianBlend

noncomputable section
namespace JacobiConcrete.Winding
open Real Set AmplitudeChart

/-- The quarter-period moment strictly dominates the adverse angular term,
uniformly for every amplitude beyond the first quarter period. -/
theorem oscillating_angular_moment_pos {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hA : π/2≤A) :
    0 < sin A*cos A+(1-k^2)*speed k A*((∫ t in (0:ℝ)..A, weightModulus k t)/k) := by
  let h := sqrt (1-k^2)
  have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have hp : 0<h := sqrt_pos.2 delta
  have hh : h^2=1-k^2 := sq_sqrt delta.le
  have d := speed_pos k hk.1 hk.2 A
  have geom : -(sin A*cos A)*(1+h) ≤ speed k A := by
    have H : (-(sin A*cos A)*(1+h))^2 ≤ speed k A^2 := by
      have e : speed k A^2 - (-(sin A*cos A)*(1+h))^2=(cos A^2-h*sin A^2)^2 := by
        rw [speed_sq _ _ hk.1 hk.2]
        have circ := sin_sq_add_cos_sq A
        grind only
      linarith only [e,sq_nonneg (cos A^2-h*sin A^2)]
    nlinarith only [H,d,sq_nonneg (-(sin A*cos A)*(1+h)-speed k A)]
  have strict := oscillating_cosine_moment_lower hk
  have incl := intervalIntegral.integral_mono_interval (μ:=MeasureTheory.volume) (f:=weightModulus k)
    (le_refl (0:ℝ)) pi_div_two_pos.le hA (Filter.Eventually.of_forall (fun t =>
      div_nonneg (mul_nonneg hk.1.le (sq_nonneg _)) (pow_nonneg (speed_pos k hk.1 hk.2 t).le 3)))
    ((weightModulus_continuous k hk.1 hk.2).intervalIntegrable 0 A)
  rw [←oscillating_complementary_moment hk] at strict
  have lt := lt_of_lt_of_le strict (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right incl hk.1.le) delta.le)
  have bound := mul_lt_mul_of_pos_left lt d
  have g : -(sin A*cos A) ≤ speed k A/(1+h) := (le_div_iff₀ (by linarith)).2 geom
  dsimp only [h] at g
  linarith only [g,bound,show speed k A*(1/(1+sqrt (1-k^2)))=speed k A/(1+sqrt (1-k^2)) by ring]

/-- Every midpoint has negative determinant in the oscillating amplitude
chart beyond the first quarter period, wherever the chart is defined. -/
theorem oscillating_jacobian_neg (σ k A η : ℝ) (hk : k∈Ioo (0:ℝ) 1)
    (hA : π/2≤A) (ca : cos A≠0) (hs : σ^2=1) :
    (jacobian (oscillatingAmplitudeChart σ) ![A,η,k]).det < 0 := by
  let H := seamDrift A k
  let I := (∫ t in (0:ℝ)..A, weightModulus k t)/k
  let s := sin A
  let c := cos A
  let d := speed k A
  have dpos : 0<d := speed_pos k hk.1 hk.2 A
  have circ : s^2+c^2=1 := sin_sq_add_cos_sq A
  have ds : d^2=1-k^2*s^2 := speed_sq k A hk.1 hk.2
  have hpos : 0<H := (oscillating_seam_drift_bijection hA).mapsTo hk
  have rate := oscillating_seam_drift_rate hk hA
  have dj : deriv (fun v => seamDrift A v / cos A) k=I/c := (rate.1.div_const _).deriv
  let j := full k hk.1 hk.2
  have ppos := firstIntegral_strictMono k hk.1 hk.2 (show 0<A by linarith [pi_pos])
  rw [firstIntegral_zero] at ppos
  have fpos := j.oscillating_f2_positive ppos
  have ff : j.oscillatingF2 (firstIntegral k A)=k^2*cos A*sin A+speed k A*(firstIntegral k A-secondIntegral k A) := by
    let p := firstIntegral k A
    dsimp only [j,JacobiFull.oscillatingF2,JacobiData.q]
    change k^2*cos (amplitude k hk.1 hk.2 p)*sin (amplitude k hk.1 hk.2 p)+speed k (amplitude k hk.1 hk.2 p)*
      (p-secondIntegral k (amplitude k hk.1 hk.2 p))=_
    rw [show amplitude k hk.1 hk.2 p=A from amplitude_integral ..]
  rw [ff] at fpos
  have f : 0<k*c*s+d*H := by
    have fp := div_pos fpos hk.1
    dsimp [c,s,d,H,seamDrift]
    rw [show k*cos A*sin A+speed k A*((firstIntegral k A-secondIntegral k A)/k) =
      (k^2*cos A*sin A+speed k A*(firstIntegral k A-secondIntegral k A))/k by field_simp [hk.1.ne'] <;> ring]
    exact fp
  have angular := oscillating_angular_moment_pos hk hA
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
    have eq : -(1/c^2)*(I/c*(k*s+d*(H/c))) = -(I*(k*c*s+d*H))/c^4 := by field_simp [cn] <;> ring
    linarith only [eq,div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos rate.2 f)) c4]
  · have e := clear (π/2)
    simp only [sin_pi_div_two,one_pow,mul_one,sub_self,mul_zero,zero_mul,zero_add,add_zero] at e
    have eq : speed k (π/2)*J (π/2) = -(H*(s*c+(1-k^2)*d*I))/c^4 := by
      rw [e]
      field_simp [cn,dpos.ne']
      grind only
    exact neg_of_mul_neg_right (eq.trans_lt (div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hpos angular))
      c4)) (speed_pos k hk.1 hk.2 _).le

end JacobiConcrete.Winding
