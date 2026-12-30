import SE2Conjugate.OscillatingSeamUnique
import Mathlib.Analysis.Calculus.Deriv.Pi

noncomputable section
namespace JacobiConcrete.Winding
open Real Set AmplitudeChart

/-- Differentiating normalized drift cancels the second integral exactly. -/
theorem oscillating_seam_drift_rate {A k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hA : π/2≤A) :
    HasDerivAt (seamDrift A) ((∫ t in (0:ℝ)..A, weightModulus k t)/k) k ∧
      0 < (∫ t in (0:ℝ)..A, weightModulus k t)/k := by
  have f := hasDerivAt_firstIntegral_modulus_integral k A hk.1 hk.2
  have g := hasDerivAt_secondIntegral_modulus k A hk.1 hk.2
  constructor
  · apply (((f.sub g).div (hasDerivAt_id' k) hk.1.ne')).congr_deriv
    simp only [Pi.sub_apply,secondModulusPrimitive]
    field_simp [hk.1.ne']; ring
  · apply div_pos _ hk.1
    apply intervalIntegral.integral_pos (by linarith [pi_pos]) (weightModulus_continuous k hk.1 hk.2).continuousOn
    · intro t _;exact div_nonneg (mul_nonneg hk.1.le (sq_nonneg _)) (pow_nonneg (speed_pos k hk.1 hk.2 t).le _)
    · refine ⟨π/2,⟨by positivity,hA⟩,?_⟩
      simp only [weightModulus,sin_pi_div_two,one_pow,mul_one]
      exact div_pos hk.1 (pow_pos (speed_pos k hk.1 hk.2 _) _)

/-- Oscillating endpoint in half-time amplitude, midpoint amplitude and modulus. -/
def oscillatingAmplitudeChart (σ : ℝ) (z : V3) : V3 :=
  let A := z 0
  let η := z 1
  let k := z 2
  let q := first 0 z-second 0 z
  let f := k^2*cos A*sin A+speed k A*q
  ![q/k*(cos η/cos A), (-σ*f/(k*cos A))*sin η, (-σ*tan A)*speed k η]

theorem oscillating_amplitude_endpoint (σ : ℝ) (z : V3) (hk : z 2∈Ioo (0:ℝ) 1) :
    let J := core (z 2) hk.1 hk.2
    let p := first 0 z
    let τ := first 1 z
    let y := oscillatingAmplitudeChart σ z
    oscillatingChart J σ (τ-p) p=(y 0,y 1,y 2) := by
  intro J p τ y
  have amp (i : Fin 3) : amplitude (z 2) hk.1 hk.2 (first i z)=z i := amplitude_integral ..
  change ((p-secondIntegral _ (amplitude _ _ _ p))*cos (amplitude _ _ _ (τ-p+p))/
    (z 2*cos (amplitude _ _ _ p)),_,_) = _
  unfold y oscillatingAmplitudeChart
  simp only [sub_add_cancel,p,τ,amp,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  apply Prod.ext
  · unfold second;ring
  · apply Prod.ext
    · change -σ*((z 2)^2*cos (amplitude _ _ _ (first 0 z))*sin (amplitude _ _ _ (first 0 z))+
        speed _ (amplitude _ _ _ (first 0 z))*(first 0 z-secondIntegral _ (amplitude _ _ _ (first 0 z))))*
        sin (amplitude _ _ _ (first 1 z))/(z 2*cos (amplitude _ _ _ (first 0 z)))=_
      rw [amp,amp];unfold second;ring
    · change -σ*sin (amplitude _ _ _ (first 0 z))*speed _ (amplitude _ _ _ (first 1 z))/
        cos (amplitude _ _ _ (first 0 z))=_
      rw [amp,amp,tan_eq_sin_div_cos];ring

private theorem jacobian_entry {f : V3 → V3} {z : V3} (df : DifferentiableAt ℝ f z)
    (i j : Fin 3) : jacobian f z i j = deriv (fun t => f (Function.update z j t) i) (z j) := by
  have axis := hasDerivAt_update z j (z j)
  have curve := df.hasFDerivAt.comp_hasDerivAt_of_eq (z j) axis (Function.update_eq_self j z).symm
  exact ((hasDerivAt_pi.mp curve i).deriv).symm

/-- The full endpoint differential in unwrapped amplitude coordinates
has nonzero determinant on the V=0 seam in every positive cell. -/
theorem oscillating_vzero_chart_regular (σ : ℝ) (z : V3) (hk : z 2∈Ioo (0:ℝ) 1)
    (hA : π/2≤z 0) (ca : cos (z 0)≠0) (seam : sin (z 1)=0) (sign : σ^2=1) :
    (jacobian (oscillatingAmplitudeChart σ) z).det ≠ 0 := by
  let k := z 2
  let A := z 0
  let η := z 1
  let f₂ := k^2*cos A*sin A+speed k A*(first 0 z-second 0 z)
  have cosη : cos (z 1)≠0 := by intro h;have H := sin_sq_add_cos_sq (z 1);rw [seam,h] at H;norm_num at H
  have sig : σ≠0 := by rintro rfl; norm_num at sign
  let J := full k hk.1 hk.2
  let p := first 0 z
  have ppos : 0<p := by
    have H := firstIntegral_strictMono k hk.1 hk.2 (show 0<A by dsimp [A];linarith [pi_pos])
    rwa [firstIntegral_zero] at H
  have fpos := J.oscillating_f2_positive ppos
  have ff : J.oscillatingF2 p=f₂ := by
    change k^2*cos (amplitude k _ _ p)*sin (amplitude k _ _ p)+speed k (amplitude k _ _ p)*
      (p-secondIntegral k (amplitude k _ _ p))=_
    rw [show amplitude k hk.1 hk.2 p=A from amplitude_integral ..];rfl
  rw [ff] at fpos
  have df : DifferentiableAt ℝ (oscillatingAmplitudeChart σ) z := by
    have dF := (first_strict 0 z hk.1 hk.2).differentiableAt
    have dE := (second_strict 0 z hk.1 hk.2).differentiableAt
    have den := mul_ne_zero hk.1.ne' ca
    have r0 := (radicand_pos (z 2) hk.1 hk.2 (z 0)).ne'
    have r1 := (radicand_pos (z 2) hk.1 hk.2 (z 1)).ne'
    apply differentiableAt_pi.mpr
    intro i; fin_cases i
    · change DifferentiableAt ℝ (fun x : V3 => (first 0 x-second 0 x)/x 2*(cos (x 1)/cos (x 0))) z
      fun_prop (disch := first | assumption | exact hk.1.ne')
    · change DifferentiableAt ℝ (fun x : V3 => -σ*(x 2^2*cos (x 0)*sin (x 0)+speed (x 2) (x 0)*(first 0 x-second 0 x))/(x 2*cos (x 0))*sin (x 1)) z
      unfold speed; fun_prop (disch := assumption)
    · change DifferentiableAt ℝ (fun x : V3 => -σ*tan (x 0)*speed (x 2) (x 1)) z
      simp only [speed,tan_eq_sin_div_cos];fun_prop (disch := assumption)
  let M := jacobian (oscillatingAmplitudeChart σ) z
  have V0 : M 1 0=0 := by
    dsimp only [M]
    rw [jacobian_entry df]
    simp [oscillatingAmplitudeChart,Function.update,seam]
  have V2 : M 1 2=0 := by
    dsimp only [M]
    rw [jacobian_entry df]
    simp [oscillatingAmplitudeChart,Function.update,seam]
  have W2 : M 2 2=0 := by
    dsimp only [M]
    rw [jacobian_entry df]
    simp [oscillatingAmplitudeChart,Function.update,seam,speed]
  have W1 : M 2 1=0 := by
    dsimp only [M]
    rw [jacobian_entry df]
    simp only [oscillatingAmplitudeChart,Matrix.cons_val_two,Function.update_self]
    convert ((hasDerivAt_speed_amplitude k η hk.1 hk.2).const_mul (-σ*tan A)).deriv using 1
    · rfl
    · dsimp [η];rw [seam];ring
  have W0 : M 2 0≠0 := by
    dsimp only [M]
    rw [jacobian_entry df]
    simp [oscillatingAmplitudeChart,Function.update,speed,seam,sig,ca]
  have V1 : M 1 1≠0 := by
    dsimp only [M]
    rw [jacobian_entry df]
    change deriv (fun t => (-σ*f₂/(k*cos A))*sin t) η≠0
    rw [((hasDerivAt_sin η).const_mul _).deriv]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr sig) fpos.ne') (mul_ne_zero hk.1.ne' ca)) cosη
  have U2 : M 0 2≠0 := by
    dsimp only [M]
    rw [jacobian_entry df]
    change deriv (fun t => seamDrift A t*(cos η/cos A)) k≠0
    have H := oscillating_seam_drift_rate hk hA
    rw [(H.1.mul_const _).deriv]
    exact mul_ne_zero H.2.ne' (div_ne_zero cosη ca)
  change M.det≠0
  rw [Matrix.det_fin_three,V0,V2,W2,W1]
  simpa using mul_ne_zero (mul_ne_zero U2 V1) W0

/-- Initial phase, physical travel time and modulus in the oscillating chart. -/
def oscillatingSourceChart (z : V3) : V3 := ![first 1 z-first 0 z,2*first 0 z,z 2]

theorem oscillating_source_jacobian (z : V3) (hk : z 2∈Ioo (0:ℝ) 1) :
    (jacobian oscillatingSourceChart z).det =
      -(2*weight (z 2) (z 0)*weight (z 2) (z 1)) ∧
    (jacobian oscillatingSourceChart z).det≠0 := by
  let D : V3 →L[ℝ] V3 := ContinuousLinearMap.pi ![dFirst 1 z-dFirst 0 z, (2:ℝ) • dFirst 0 z, coord 2]
  have deriv : HasStrictFDerivAt oscillatingSourceChart D z := by
    apply hasStrictFDerivAt_pi.mpr
    intro i; fin_cases i
    · exact (first_strict 1 z hk.1 hk.2).sub (first_strict 0 z hk.1 hk.2)
    · exact (first_strict 0 z hk.1 hk.2).const_mul 2
    · exact hasStrictFDerivAt_apply _ _
  have eq : (jacobian oscillatingSourceChart z).det= -(2*weight (z 2) (z 0)*weight (z 2) (z 1)) := by
    unfold jacobian
    rw [deriv.hasFDerivAt.fderiv]
    erw [Matrix.det_fin_three]
    simp [D,dFirst,coord];ring
  refine ⟨eq,?_⟩
  rw [eq];unfold weight
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (one_div_ne_zero (speed_pos _ hk.1 hk.2 _).ne'))
    (one_div_ne_zero (speed_pos _ hk.1 hk.2 _).ne'))

/-- At every positive-cell source reaching V=0, both coordinate Jacobians
are nonsingular. The two maps use the same local amplitude parameters. -/
theorem oscillating_vzero_source_regular {U W σ k τ p : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (sign : σ^2=1) (n : ℕ) (cell : 0<n) (hp : 0<p) (band : |p-2*n*K k|<K k)
    (hit : oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(U,0,W)) :
    let z : V3 := ![amplitude k hk.1 hk.2 p,amplitude k hk.1 hk.2 τ,k]
    oscillatingSourceChart z=![τ-p,2*p,k] ∧ oscillatingAmplitudeChart σ z=![U,0,W] ∧
      (jacobian oscillatingSourceChart z).det≠0 ∧ (jacobian (oscillatingAmplitudeChart σ) z).det≠0 := by
  intro z
  have inv (x : ℝ) := integral_amplitude k hk.1 hk.2 x
  have h0 : first 0 z=p := inv p
  have h1 : first 1 z=τ := inv τ
  have src : oscillatingSourceChart z=![τ-p,2*p,k] := by unfold oscillatingSourceChart; rw [h0,h1];rfl
  have endpoint := oscillating_amplitude_endpoint σ z hk
  dsimp only at endpoint
  rw [h0,h1] at endpoint
  have vals := endpoint.symm.trans hit
  have out : oscillatingAmplitudeChart σ z=![U,0,W] := by
    ext i;fin_cases i
    · exact congrArg Prod.fst vals
    · exact congrArg (fun y : ℝ×ℝ×ℝ => y.2.1) vals
    · exact congrArg (fun y : ℝ×ℝ×ℝ => y.2.2) vals
  have recon := oscillating_vzero_recover hk sign n hp band hit
  have arg : z 0=(n:ℝ)*π+arctan (-σ*W) := by
    change amplitude k hk.1 hk.2 p=_
    rw [recon.1,amplitude_integral]
  have one : (1:ℝ)≤n := by exact_mod_cast cell
  have high : π/2≤z 0 := by rw [arg];nlinarith [mul_le_mul_of_nonneg_right one pi_pos.le,neg_pi_div_two_lt_arctan (-σ*W)]
  have cp : cos (z 0)≠0 := by
    rw [arg,add_comm,cos_add_nat_mul_pi]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩).ne'
  exact ⟨src,out,(oscillating_source_jacobian z hk).2,
    oscillating_vzero_chart_regular σ z hk high cp recon.2.2.1 sign⟩

end JacobiConcrete.Winding
