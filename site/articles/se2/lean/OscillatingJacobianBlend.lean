import SE2Conjugate.OscillatingOctantCover

noncomputable section
namespace JacobiConcrete.Winding
open Real Set AmplitudeChart

private def uRad (k A : ℝ) := seamDrift A k / cos A
private def vRad (k A : ℝ) := k*sin A+speed k A*uRad k A
private def poly (u v a b j l t T k x : ℝ) :=
  -T*(1-k^2*x)*(u*l*x+j*v*(1-x))+
  t*k^2*x*(1-x)*(a*l-j*b)-t*k*x*(a*v*(1-x)+u*b*x)

private theorem separates (k A η σ : ℝ) (hk : k≠0) (ca : cos A≠0) :
    oscillatingAmplitudeChart σ ![A,η,k] =
      ![uRad k A*cos η,-σ*vRad k A*sin η,-σ*tan A*speed k η] := by
  ext i;fin_cases i <;>
    simp [oscillatingAmplitudeChart,first,second,uRad,vRad,seamDrift] <;> field_simp [hk,ca]

private theorem radial_rates {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ca : cos A≠0) :
    let u := uRad k A
    let j := deriv (fun x => uRad x A) k
    let s := sin A
    let c := cos A
    let d := speed k A
    let a := k*s^2/(d*c)+u*(s/c)
    HasDerivAt (uRad k) a A ∧ HasDerivAt (fun x => uRad x A) j k ∧
    HasDerivAt (vRad k) (k*c+(-k^2*s*c/d)*u+d*a) A ∧
    HasDerivAt (fun x => vRad x A) (s+(-k*s^2/d)*u+d*j) k := by
  intro u j s c d a
  have pos := (speed_pos k hk.1 hk.2 A).ne'
  have du : HasDerivAt (uRad k) a A := by
    apply ((((hasDerivAt_firstIntegral k hk.1 hk.2 A).sub (hasDerivAt_secondIntegral k A)).div_const k).div (hasDerivAt_cos A) ca).congr_deriv
    dsimp [a,u,s,c,d,uRad,seamDrift,weight]
    field_simp [pos,hk.1.ne',ca]
    linear_combination -cos A*(speed_sq k A hk.1 hk.2)
  have dj : HasDerivAt (fun x => uRad x A) j k := by
    have H := (((hasDerivAt_firstIntegral_modulus k A hk.1 hk.2).sub
      (hasDerivAt_secondIntegral_modulus k A hk.1 hk.2)).div (hasDerivAt_id' k) hk.1.ne').div_const (cos A)
    exact H.differentiableAt.hasDerivAt
  refine ⟨du,dj,?_,?_⟩
  · apply (((hasDerivAt_sin A).const_mul k).add ((hasDerivAt_speed_amplitude k A hk.1 hk.2).mul du)).congr_deriv
    dsimp [c,s,d,u];ring
  · apply (((hasDerivAt_id' k).mul_const s).add ((hasDerivAt_speed_modulus k A hk.1 hk.2).mul dj)).congr_deriv
    dsimp [s,d,speedModulus];ring

private theorem jacEntry {f : V3 → V3} {z : V3} (df : DifferentiableAt ℝ f z)
    (i j : Fin 3) : jacobian f z i j = deriv (fun t => f (Function.update z j t) i) (z j) := by
  have axis := hasDerivAt_update z j (z j)
  have curve := df.hasFDerivAt.comp_hasDerivAt_of_eq (z j) axis (Function.update_eq_self j z).symm
  exact ((hasDerivAt_pi.mp curve i).deriv).symm

theorem oscillating_jacobian_quadratic (k A η σ : ℝ) (hk : k∈Ioo (0:ℝ) 1) (ca : cos A≠0) (hs : σ^2=1) :
    let u := uRad k A
    let v := vRad k A
    let j := deriv (fun x => uRad x A) k
    let a := k*sin A^2/(speed k A*cos A)+u*(sin A/cos A)
    let b := k*cos A+(-k^2*sin A*cos A/speed k A)*u+speed k A*a
    let l := sin A+(-k*sin A^2/speed k A)*u+speed k A*j
    speed k η*(jacobian (oscillatingAmplitudeChart σ) ![A,η,k]).det =
      poly u v a b j l (tan A) (1/cos A^2) k (sin η^2) := by
  intro u v j a b l
  let z : V3 := ![A,η,k]
  have dom : z 2∈Ioo (0:ℝ) 1 := hk
  have ca' : cos (z 0)≠0 := ca
  have df : DifferentiableAt ℝ (oscillatingAmplitudeChart σ) z := by
    have dF := (first_strict 0 z dom.1 dom.2).differentiableAt
    have dE := (second_strict 0 z dom.1 dom.2).differentiableAt
    have den := mul_ne_zero dom.1.ne' ca'
    have r0 := (radicand_pos (z 2) dom.1 dom.2 (z 0)).ne'
    have r1 := (radicand_pos (z 2) dom.1 dom.2 (z 1)).ne'
    apply differentiableAt_pi.mpr
    intro i; fin_cases i
    · change DifferentiableAt ℝ (fun x : V3 => (first 0 x-second 0 x)/x 2*(cos (x 1)/cos (x 0))) z
      fun_prop (disch := first | assumption | exact dom.1.ne')
    · change DifferentiableAt ℝ (fun x : V3 => -σ*(x 2^2*cos (x 0)*sin (x 0)+speed (x 2) (x 0)*(first 0 x-second 0 x))/(x 2*cos (x 0))*sin (x 1)) z
      unfold speed; fun_prop (disch := assumption)
    · change DifferentiableAt ℝ (fun x : V3 => -σ*tan (x 0)*speed (x 2) (x 1)) z
      simp only [speed,tan_eq_sin_div_cos];fun_prop (disch := assumption)

  obtain ⟨ua,uk,va,vk⟩ := radial_rates hk ca
  let M := jacobian (oscillatingAmplitudeChart σ) z
  have upd0 (x : ℝ) : Function.update z 0 x=![x,η,k] := by ext i;fin_cases i <;> simp [z,Function.update]
  have upd1 (x : ℝ) : Function.update z 1 x=![A,x,k] := by ext i;fin_cases i <;> simp [z,Function.update]
  have upd2 (x : ℝ) : Function.update z 2 x=![A,η,x] := by ext i;fin_cases i <;> simp [z,Function.update]
  have sepA : (fun x => oscillatingAmplitudeChart σ ![x,η,k]) =ᶠ[nhds A]
      fun x => ![uRad k x*cos η,-σ*vRad k x*sin η,-σ*tan x*speed k η] := by
    filter_upwards [continuous_cos.continuousAt.eventually_ne ca] with x hx using separates k x η σ hk.1.ne' hx
  have sepK : (fun x => oscillatingAmplitudeChart σ ![A,η,x]) =ᶠ[nhds k]
      fun x => ![uRad x A*cos η,-σ*vRad x A*sin η,-σ*tan A*speed x η] := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with x hx using separates x A η σ hx.1.ne' ca
  have sepE (x : ℝ) := separates k A x σ hk.1.ne' ca
  have m00 : M 0 0=a*cos η := by
    rw [show M 0 0=_ from jacEntry df 0 0]
    have eq : (fun x => oscillatingAmplitudeChart σ (Function.update z 0 x) 0) =ᶠ[nhds A]
        fun x => uRad k x*cos η := by
      filter_upwards [sepA] with x hx
      simpa [upd0,upd1,upd2,u,v] using congrFun hx (0 : Fin 3)
    exact eq.deriv_eq.trans (ua.mul_const (cos η)).deriv
  have m01 : M 0 1=u*(-sin η) := by
    rw [show M 0 1=_ from jacEntry df 0 1]
    have eq : (fun x => oscillatingAmplitudeChart σ (Function.update z 1 x) 0) =ᶠ[nhds η]
        fun x => u*cos x := by
      apply Filter.Eventually.of_forall; intro x;have hx := sepE x
      simpa [upd0,upd1,upd2,u,v] using congrFun hx (0 : Fin 3)
    exact eq.deriv_eq.trans ((hasDerivAt_cos η).const_mul u).deriv
  have m02 : M 0 2=j*cos η := by
    rw [show M 0 2=_ from jacEntry df 0 2]
    have eq : (fun x => oscillatingAmplitudeChart σ (Function.update z 2 x) 0) =ᶠ[nhds k]
        fun x => uRad x A*cos η := by
      filter_upwards [sepK] with x hx
      simpa [upd0,upd1,upd2,u,v] using congrFun hx (0 : Fin 3)
    exact eq.deriv_eq.trans (uk.mul_const (cos η)).deriv
  have m10 : M 1 0=(-σ*b)*sin η := by
    rw [show M 1 0=_ from jacEntry df 1 0]
    have eq : (fun x => oscillatingAmplitudeChart σ (Function.update z 0 x) 1) =ᶠ[nhds A]
        fun x => -σ*vRad k x*sin η := by
      filter_upwards [sepA] with x hx
      simpa [upd0,upd1,upd2,u,v] using congrFun hx (1 : Fin 3)
    exact eq.deriv_eq.trans ((va.const_mul (-σ)).mul_const (sin η)).deriv
  have m11 : M 1 1=(-σ*v)*cos η := by
    rw [show M 1 1=_ from jacEntry df 1 1]
    have eq : (fun x => oscillatingAmplitudeChart σ (Function.update z 1 x) 1) =ᶠ[nhds η]
        fun x => -σ*v*sin x := by
      apply Filter.Eventually.of_forall; intro x;have hx := sepE x
      simpa [upd0,upd1,upd2,u,v] using congrFun hx (1 : Fin 3)
    exact eq.deriv_eq.trans ((hasDerivAt_sin η).const_mul (-σ*v)).deriv
  have m12 : M 1 2=(-σ*l)*sin η := by
    rw [show M 1 2=_ from jacEntry df 1 2]
    have eq : (fun x => oscillatingAmplitudeChart σ (Function.update z 2 x) 1) =ᶠ[nhds k]
        fun x => -σ*vRad x A*sin η := by
      filter_upwards [sepK] with x hx
      simpa [upd0,upd1,upd2,u,v] using congrFun hx (1 : Fin 3)
    exact eq.deriv_eq.trans ((vk.const_mul (-σ)).mul_const (sin η)).deriv
  have m20 : M 2 0=(-σ*(1/cos A^2))*speed k η := by
    rw [show M 2 0=_ from jacEntry df 2 0]
    have eq : (fun x => oscillatingAmplitudeChart σ (Function.update z 0 x) 2) =ᶠ[nhds A]
        fun x => -σ*tan x*speed k η := by
      filter_upwards [sepA] with x hx
      simpa [upd0,upd1,upd2,u,v] using congrFun hx (2 : Fin 3)
    exact eq.deriv_eq.trans (((hasDerivAt_tan ca).const_mul (-σ)).mul_const (speed k η)).deriv
  have m21 : M 2 1=(-σ*tan A)*(-k^2*sin η*cos η/speed k η) := by
    rw [show M 2 1=_ from jacEntry df 2 1]
    have eq : (fun x => oscillatingAmplitudeChart σ (Function.update z 1 x) 2) =ᶠ[nhds η]
        fun x => -σ*tan A*speed k x := by
      apply Filter.Eventually.of_forall; intro x;have hx := sepE x
      simpa [upd0,upd1,upd2,u,v] using congrFun hx (2 : Fin 3)
    exact eq.deriv_eq.trans ((hasDerivAt_speed_amplitude k η hk.1 hk.2).const_mul (-σ*tan A)).deriv
  have m22 : M 2 2=(-σ*tan A)*(-k*sin η^2/speed k η) := by
    rw [show M 2 2=_ from jacEntry df 2 2]
    have eq : (fun x => oscillatingAmplitudeChart σ (Function.update z 2 x) 2) =ᶠ[nhds k]
        fun x => -σ*tan A*speed x η := by
      filter_upwards [sepK] with x hx
      simpa [upd0,upd1,upd2,u,v] using congrFun hx (2 : Fin 3)
    exact eq.deriv_eq.trans ((hasDerivAt_speed_modulus k η hk.1 hk.2).const_mul (-σ*tan A)).deriv
  change speed k η*M.det=_
  rw [Matrix.det_fin_three,m00,m01,m02,m10,m11,m12,m20,m21,m22]
  unfold poly
  have hD := speed_sq k η hk.1 hk.2
  have circle := sin_sq_add_cos_sq η
  field_simp [(speed_pos k hk.1 hk.2 η).ne',ca]
  grind only

private theorem polynomial_blend (k s c d u j x : ℝ) (hc : c≠0) (hd : d≠0)
    (circle : s^2+c^2=1) (speedEq : d^2=1-k^2*s^2) :
    let a := k*s^2/(d*c)+u*(s/c)
    let v := k*s+d*u
    let b := k*c+(-k^2*s*c/d)*u+d*a
    let l := s+(-k*s^2/d)*u+d*j
    let P := poly u v a b j l (s/c) (1/c^2) k
    d^2*P x=(1-k^2*s^2*x)*(d^2*(1-x)*P 0+x*P 1) := by
  dsimp only [poly]
  field_simp [hc,hd]
  grind only

/-- After multiplying by the positive midpoint speed and dividing by
1-k² sin²(A) sin²(η), the actual determinant is affine in sin²(η).
The two endpoint values are the determinants on the two coordinate seams. -/
theorem oscillating_jacobian_interpolation (σ k A η : ℝ) (hk : k∈Ioo (0:ℝ) 1)
    (ca : cos A≠0) (hs : σ^2=1) :
    let J := fun t => (jacobian (oscillatingAmplitudeChart σ) ![A,t,k]).det
    let x := sin η^2
    let d := speed k A
    d^2*speed k η*J η =
      (1-k^2*sin A^2*x)*(d^2*(1-x)*J 0+x*(sqrt (1-k^2)*J (π/2))) := by
  intro J x d
  let u := uRad k A
  let j := deriv (fun v => uRad v A) k
  have B := polynomial_blend k (sin A) (cos A) d u j x ca (speed_pos k hk.1 hk.2 A).ne'
    (sin_sq_add_cos_sq _) (speed_sq k A hk.1 hk.2)
  have f := oscillating_jacobian_quadratic k A η σ hk ca hs
  have g := oscillating_jacobian_quadratic k A 0 σ hk ca hs
  have h := oscillating_jacobian_quadratic k A (π/2) σ hk ca hs
  simp only [sin_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    show speed k 0=1 by simp [speed],one_mul] at g
  simp only [sin_pi_div_two,one_pow,show speed k (π/2)=sqrt (1-k^2) by simp [speed]] at h
  dsimp only at B f g h
  simp only [tan_eq_sin_div_cos] at f g h
  rw [mul_assoc,show speed k η*J η=_ from f,show J 0=_ from g,show sqrt (1-k^2)*J (π/2)=_ from h]
  exact B

/-- If both seam determinants are negative, the endpoint map is regular at
every midpoint in the same amplitude slice. -/
theorem oscillating_jacobian_neg_of_seams (σ k A η : ℝ) (hk : k∈Ioo (0:ℝ) 1)
    (ca : cos A≠0) (hs : σ^2=1)
    (h0 : (jacobian (oscillatingAmplitudeChart σ) ![A,0,k]).det < 0)
    (h1 : (jacobian (oscillatingAmplitudeChart σ) ![A,π/2,k]).det < 0) :
    (jacobian (oscillatingAmplitudeChart σ) ![A,η,k]).det < 0 := by
  have blend := oscillating_jacobian_interpolation σ k A η hk ca hs
  dsimp only at blend
  have x0 := sq_nonneg (sin η)
  have x1 := sin_sq_le_one η
  have d := speed_pos k hk.1 hk.2 A
  have e := speed_pos k hk.1 hk.2 η
  have w := radicand_pos k hk.1 hk.2 A
  have factor : 0 < 1-k^2*sin A^2*sin η^2 := by
    nlinarith only [w,mul_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg (sin A))) (sub_nonneg.mpr x1)]
  have comp : 0 < sqrt (1-k^2) := sqrt_pos.2 (by nlinarith [hk.1,hk.2,mul_pos (sub_pos.mpr hk.2) (show 0<1+k by linarith [hk.1])])
  have right := mul_neg_of_pos_of_neg comp h1
  have left := mul_neg_of_pos_of_neg (sq_pos_of_pos d) h0
  by_contra! h
  have nonneg := mul_nonneg (mul_nonneg (sq_nonneg (speed k A)) e.le) h
  by_cases zero : sin η^2=0
  · rw [zero] at blend
    simp only [mul_zero,sub_zero,mul_one,zero_mul,add_zero,one_mul] at blend
    linarith
  · have neg := mul_neg_of_pos_of_neg (lt_of_le_of_ne x0 (Ne.symm zero)) right
    have le := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr x1) left.le
    rw [mul_right_comm (speed k A^2) (1-sin η^2),mul_comm _ (1-sin η^2)] at blend
    linarith only [blend,nonneg,mul_neg_of_pos_of_neg factor (add_neg_of_nonpos_of_neg le neg)]

end JacobiConcrete.Winding
