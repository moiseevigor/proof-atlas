import SE2Conjugate.OscillatingSignedSources

noncomputable section
namespace JacobiConcrete.Winding
open Real Set AmplitudeChart

private theorem moving_seam_rate {A : ℝ → ℝ} {a k : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (dA : HasDerivAt A a k) :
    HasDerivAt (fun x => seamDrift (A x) x)
      ((∫ t in (0:ℝ)..A k, weightModulus k t)/k+k*sin (A k)^2/speed k (A k)*a) k := by
  let u := A k
  have pair := (hasDerivAt_id' k).prodMk dA
  have f := (hasStrictFDerivAt_firstIntegral k u hk.1 hk.2).hasFDerivAt.comp_hasDerivAt k pair
  have g := (hasStrictFDerivAt_secondIntegral k u hk.1 hk.2).hasFDerivAt.comp_hasDerivAt k pair
  have eq := (hasDerivAt_firstIntegral_modulus k u hk.1 hk.2).unique
    (hasDerivAt_firstIntegral_modulus_integral k u hk.1 hk.2)
  apply (((f.sub g).div (hasDerivAt_id' k) hk.1.ne')).congr_deriv
  simp only [integralDifferential_apply,Function.comp_apply,Pi.sub_apply,eq,mul_one,secondModulusPrimitive]
  dsimp only [u] at *
  unfold weight
  field_simp [hk.1.ne',(speed_pos k hk.1 hk.2 (A k)).ne']
  linear_combination -k*a*(speed_sq k (A k) hk.1 hk.2)

/-- The signed level has the displayed derivative at every interior modulus,
and that derivative is strictly positive in every positive cell. -/
theorem oscillating_signed_level_rate (w : ℝ) (n : ℕ) (hn : 0<n) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let A := n*π-arctan (w/sqrt (1-k^2))
    let d := sqrt (1+w^2)*((∫ t in (0:ℝ)..A, weightModulus k t)/k)-w/((1-k^2)*sqrt (1-k^2+w^2))
    HasDerivAt (adverseSeamLevel n w) d k ∧ 0<d := by
    let h := sqrt (1-k^2)
    let L := sqrt (1-k^2+w^2)
    let C := sqrt (1+w^2)
    let A := fun x : ℝ => n*π-arctan (w/sqrt (1-x^2))
    have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
    have hp : 0<h := sqrt_pos.mpr delta
    have hh : h^2=1-k^2 := sq_sqrt delta.le
    have lp : 0<L := sqrt_pos.mpr (by nlinarith [sq_nonneg w])
    have ll : L^2=h^2+w^2 := by dsimp [L];rw [sq_sqrt (by nlinarith [sq_nonneg w]),hh]
    have cp : 0<C := sqrt_pos.mpr (by positivity)
    have cc : C^2=1+w^2 := sq_sqrt (by positivity)
    have d := (hasDerivAt_const k (1:ℝ)).sub ((hasDerivAt_id' k).pow 2)
    have dh : HasDerivAt (fun x : ℝ => sqrt (1-x^2)) (-k/h) k := by
      apply (d.sqrt delta.ne').congr_deriv; dsimp [h];ring
    have dl : HasDerivAt (fun x : ℝ => sqrt (1-x^2+w^2)) (-k/L) k := by
      apply ((d.add_const (w^2)).sqrt (by change 1-k^2+w^2 ≠ 0; nlinarith [sq_nonneg w])).congr_deriv;dsimp [L];ring
    have da : HasDerivAt A (-(w*k)/(h*L^2)) k := by
      apply (((hasDerivAt_const k w).div dh hp.ne').arctan.const_sub ((n:ℝ)*π)).congr_deriv
      change -(1/(1+(w/h)^2)*((0*h-w*(-k/h))/h^2))=_
      field_simp [hp.ne',lp.ne'];ring_nf at ll ⊢; nlinarith only [congrArg (fun x => -w*k*x) ll]
    have sqsin : sin (A k)^2=w^2/L^2 := by
      have angle : A k= -(arctan (w/h))+n*π := by dsimp [A,h];ring
      rw [angle,sin_add_nat_mul_pi,mul_pow,neg_one_pow_sq,one_mul,sin_neg,neg_sq,sin_sq_arctan]
      field_simp [hp.ne',lp.ne'];nlinarith only [congrArg (fun x => w^2*x) ll]
    have ds : speed k (A k)=h*C/L := by
      apply (sq_eq_sq₀ (speed_pos k hk.1 hk.2 _).le (by positivity)).mp
      rw [speed_sq _ _ hk.1 hk.2,sqsin,div_pow,mul_pow,cc]
      field_simp [lp.ne'];nlinarith only [ll,hh,congrArg (fun x => x*w^2) hh]
    have one : (1:ℝ)≤n := by exact_mod_cast hn
    have hA : π/2≤A k := by dsimp [A];nlinarith [mul_le_mul_of_nonneg_right one pi_pos.le,arctan_lt_pi_div_two (w/sqrt (1-k^2))]
    have pos : 0<C*((∫ t in (0:ℝ)..A k, weightModulus k t)/k)-w/((1-k^2)*L) := by
      by_cases hw : 0≤w
      · have P := oscillating_adverse_slope_pos hk hw hA
        change 0<C*_-w/(h^2*sqrt (h^2+w^2)) at P
        rwa [hh] at P
      · exact sub_pos.mpr (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hw) (mul_pos delta lp).le)
          (mul_pos cp (oscillating_seam_drift_rate hk hA).2))
    refine ⟨?_,pos⟩
    apply (((moving_seam_rate hk da).const_mul C).sub (((hasDerivAt_id' k).mul_const w).div dl lp.ne')).congr_deriv
    change C*(_+k*sin (A k)^2/speed k (A k)*(-(w*k)/(h*L^2)))-((1*w*L-k*w*(-k/L))/L^2)=C*_-w/((1-k^2)*L)
    rw [←hh,sqsin,ds]
    field_simp [hp.ne',lp.ne',cp.ne',hk.1.ne']
    ring_nf
    grind only

/-- V varies with nonzero speed when the modulus moves at fixed W and
fixed midpoint on the U=0 seam. This uses the actual amplitude chart. -/
theorem oscillating_uzero_tangent {k η σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (seam : cos η=0)
    (sign : σ^2=1) (w : ℝ) (n : ℕ) (hn : 0<n) :
    let z := fun x : ℝ => ![(n:ℝ)*π-arctan (w/sqrt (1-x^2)),η,x]
    (∀ x∈Ioo (0:ℝ) 1, oscillatingAmplitudeChart σ (z x) 0=0 ∧
      oscillatingAmplitudeChart σ (z x) 2=σ*w) ∧
    deriv (fun x => oscillatingAmplitudeChart σ (z x) 1) k ≠ 0 := by
  intro z
  have sq : sin η^2=1 := by have H := sin_sq_add_cos_sq η;rw [seam] at H;linarith
  constructor
  · intro x hx
    have dη : speed x η=sqrt (1-x^2) := by unfold speed;rw [sq,mul_one]
    have h : 0<sqrt (1-x^2) := sqrt_pos.mpr (by nlinarith [hx.1,hx.2])
    have angle : (n:ℝ)*π-arctan (w/sqrt (1-x^2))= -arctan (w/sqrt (1-x^2))+n*π := by ring
    constructor
    · change _*(cos η/_)=0;rw [seam,zero_div,mul_zero]
    · change -σ*tan (_-_)*speed x η=_
      rw [angle,tan_add_nat_mul_pi,tan_neg,tan_arctan,dη];field_simp [h.ne']
  · let c := -σ*((-1:ℝ)^n)*sin η
    have eq : (fun x => oscillatingAmplitudeChart σ (z x) 1) =ᶠ[nhds k]
        fun x => c*adverseSeamLevel n w x := by
      filter_upwards [Ioo_mem_nhds hk.1 hk.2] with x hx
      let A := (n:ℝ)*π-arctan (w/sqrt (1-x^2))
      change -σ*(x^2*cos A*sin A+speed x A*(firstIntegral x A-secondIntegral x A))/(x*cos A)*sin η=_
      have f := oscillating_adverse_factor hx w n
      change (_+_*_)/(x*cos A)=_*adverseSeamLevel n w x at f
      dsimp [c];rw [show -σ*(x^2*cos A*sin A+speed x A*(firstIntegral x A-secondIntegral x A))/(x*cos A)*sin η=
        -σ*((x^2*cos A*sin A+speed x A*(firstIntegral x A-secondIntegral x A))/(x*cos A))*sin η by ring]
      change (x^2*cos A*sin A+speed x A*(firstIntegral x A-secondIntegral x A))/(x*cos A)=_ at f
      rw [f];ring
    have rate := oscillating_signed_level_rate w n hn hk
    have sig : σ≠0 := by intro H;rw [H] at sign;norm_num at sign
    have sn : sin η≠0 := by intro H;rw [H] at sq;norm_num at sq
    rw [eq.deriv_eq,(rate.1.const_mul c).deriv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr sig) (pow_ne_zero _ (by norm_num))) sn) rate.2.ne'


private def seamCoordinates (n : ℕ) (y : V3) : V3 :=
  ![n*π-arctan (y 0/sqrt (1-y 2^2)),y 1,y 2]

private theorem jacobian_entry {f : V3 → V3} {z : V3} (df : DifferentiableAt ℝ f z)
    (i j : Fin 3) : jacobian f z i j = deriv (fun t => f (Function.update z j t) i) (z j) := by
  have axis := hasDerivAt_update z j (z j)
  have curve := df.hasFDerivAt.comp_hasDerivAt_of_eq (z j) axis (Function.update_eq_self j z).symm
  exact ((hasDerivAt_pi.mp curve i).deriv).symm

/-- The full amplitude endpoint is regular on the U=0 seam in every
positive cell. The signed spatial parameter is unrestricted. -/
theorem oscillating_uzero_chart_regular (σ : ℝ) (sign : σ^2=1) (n : ℕ) (hn : 0<n)
    (w η k : ℝ) (hk : k∈Ioo (0:ℝ) 1) (seam : cos η=0) :
    (jacobian (oscillatingAmplitudeChart σ) ![n*π-arctan (w/sqrt (1-k^2)),η,k]).det≠0 := by
  let y : V3 := ![w,η,k]
  let P := seamCoordinates n
  let z := P y
  let A := n*π-arctan (w/sqrt (1-k^2))
  have angle : A= -arctan (w/sqrt (1-k^2))+n*π := by dsimp [A];ring
  have ca : cos (z 0)≠0 := by
    change cos A≠0
    rw [angle,cos_add_nat_mul_pi,cos_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (cos_arctan_pos _).ne'
  have dom : z 2∈Ioo (0:ℝ) 1 := hk
  have df : DifferentiableAt ℝ (oscillatingAmplitudeChart σ) z := by
    have dF := (first_strict 0 z dom.1 dom.2).differentiableAt
    have dE := (second_strict 0 z dom.1 dom.2).differentiableAt
    have den := mul_ne_zero dom.1.ne' ca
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
  have delta : 0<1-y 2^2 := by change 0<1-k^2;nlinarith [hk.1,hk.2]
  have dp : DifferentiableAt ℝ P y := by
    apply differentiableAt_pi.mpr
    intro i; fin_cases i
    · change DifferentiableAt ℝ (fun x : V3 => n*π-arctan (x 0/sqrt (1-x 2^2))) y
      apply DifferentiableAt.const_sub
      apply (hasDerivAt_arctan _).differentiableAt.comp y
      fun_prop (disch := first | exact delta.ne' | exact (sqrt_pos.mpr delta).ne')
    · exact differentiableAt_apply ..
    · exact differentiableAt_apply ..
  let F := oscillatingAmplitudeChart σ ∘ P
  have dF : DifferentiableAt ℝ F y := df.comp y dp
  let M := jacobian F y
  have u0 : M 0 0=0 := by
    rw [show M 0 0=_ from jacobian_entry dF 0 0]
    simp [F,P,seamCoordinates,y,Function.update,oscillatingAmplitudeChart,seam]
  have u2 : M 0 2=0 := by
    rw [show M 0 2=_ from jacobian_entry dF 0 2]
    simp [F,P,seamCoordinates,y,Function.update,oscillatingAmplitudeChart,seam]
  have tangent := oscillating_uzero_tangent hk seam sign w n hn
  have v2 : M 1 2≠0 := by
    rw [show M 1 2=_ from jacobian_entry dF 1 2]
    simpa [F,P,seamCoordinates,y,Function.update] using tangent.2
  have w2 : M 2 2=0 := by
    rw [show M 2 2=_ from jacobian_entry dF 2 2]
    have eq : (fun x => F (Function.update y 2 x) 2) =ᶠ[nhds k] fun _ => σ*w := by
      filter_upwards [Ioo_mem_nhds hk.1 hk.2] with x hx
      simpa [F,P,seamCoordinates,y,Function.update] using (tangent.1 x hx).2
    exact eq.deriv_eq.trans (deriv_const ..)
  have w0 : M 2 0≠0 := by
    rw [show M 2 0=_ from jacobian_entry dF 2 0]
    have eq : (fun x => F (Function.update y 0 x) 2) = fun x => σ*x := by
      funext x;simpa [F,P,seamCoordinates,y,Function.update] using
        ((oscillating_uzero_tangent hk seam sign x n hn).1 k hk).2
    rw [eq];simp;intro h;rw [h] at sign;norm_num at sign
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have bound : π/2≤A := by dsimp [A];nlinarith [mul_le_mul_of_nonneg_right one pi_pos.le,arctan_lt_pi_div_two (w/sqrt (1-k^2))]
  have pos : 0<seamDrift A k := (oscillating_seam_drift_bijection bound).mapsTo hk
  have sn : sin η≠0 := by intro h;have H := sin_sq_add_cos_sq η;rw [h,seam] at H;norm_num at H
  have u1 : M 0 1≠0 := by
    rw [show M 0 1=_ from jacobian_entry dF 0 1]
    have eq : (fun x => F (Function.update y 1 x) 0)=fun x => seamDrift A k*(cos x/cos A) := by
      funext x;simp [F,P,y,A,seamCoordinates,oscillatingAmplitudeChart,first,second,seamDrift,Function.update]
    rw [eq,show y 1=η from rfl,(((hasDerivAt_cos η).div_const (cos A)).const_mul (seamDrift A k)).deriv]
    exact mul_ne_zero pos.ne' (div_ne_zero (neg_ne_zero.mpr sn) ca)
  have det : M.det≠0 := by
    rw [Matrix.det_fin_three,u0,u2,w2];simpa using mul_ne_zero (mul_ne_zero u1 v2) w0
  have chain : M=jacobian (oscillatingAmplitudeChart σ) z * jacobian P y := by
    change jacobian (oscillatingAmplitudeChart σ ∘ P) y=_
    rw [jacobian_eq_linearMatrix,jacobian_eq_linearMatrix,jacobian_eq_linearMatrix,
      fderiv_comp y df dp,linearMatrix_comp]
  rw [chain,Matrix.det_mul] at det
  exact left_ne_zero_of_mul det

/-- At every positive-cell source reaching U=0, both coordinate Jacobians
are nonsingular. The two maps use the same local amplitude parameters. -/
theorem oscillating_uzero_source_regular {V W σ k τ p : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (sign : σ^2=1) (n : ℕ) (cell : 0<n) (hp : 0<p) (band : |p-2*n*K k|<K k)
    (hit : oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(0,V,W)) :
    let z : V3 := ![amplitude k hk.1 hk.2 p,amplitude k hk.1 hk.2 τ,k]
    oscillatingSourceChart z=![τ-p,2*p,k] ∧ oscillatingAmplitudeChart σ z=![0,V,W] ∧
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
  have out : oscillatingAmplitudeChart σ z=![0,V,W] := by
    ext i;fin_cases i
    · exact congrArg Prod.fst vals
    · exact congrArg (fun y : ℝ×ℝ×ℝ => y.2.1) vals
    · exact congrArg (fun y : ℝ×ℝ×ℝ => y.2.2) vals
  have hit' : oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(0,V,σ*(σ*W)) := by
    rwa [show σ*(σ*W)=W by linear_combination W*sign]
  have recon := oscillating_signed_recover hk sign n hp band hit'
  let η := amplitude k hk.1 hk.2 τ
  have E := oscillating_uzero_chart_regular σ sign n cell (σ*W) η k hk recon.2.2.1
  refine ⟨src,out,(oscillating_source_jacobian z hk).2,?_⟩
  dsimp only [z]
  rw [recon.1,amplitude_integral]
  exact E

end JacobiConcrete.Winding
