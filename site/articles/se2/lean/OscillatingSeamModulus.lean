import SE2Conjugate.WindingReconstruction
import SE2Conjugate.AmplitudeResidual

noncomputable section
namespace JacobiConcrete.Winding
open Real Set Filter Topology HalfTurn

/-- Normalized Jacobi drift at fixed unwrapped amplitude. -/
def seamDrift (A k : ℝ) := (firstIntegral k A-secondIntegral k A)/k

private def density (k t : ℝ) := k*sin t^2/speed k t

private theorem density_cont {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) : Continuous (density k) :=
  Continuous.div (by fun_prop) (speed_continuous k)
    (fun t => (speed_pos k hk.1 hk.2 t).ne')

private theorem integral_form {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (A : ℝ) :
    seamDrift A k=∫ t in (0:ℝ)..A, density k t := by
  have eq := arc_density hk 0 A
  simp only [arcDisplacement,firstIntegral_zero,secondIntegral_zero,sub_zero] at eq
  rw [seamDrift,eq,←intervalIntegral.integral_div]
  exact intervalIntegral.integral_congr (fun t _ => by unfold density; field_simp [hk.1.ne'])

private theorem split_drift {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (A : ℝ) :
    seamDrift A k=H k+∫ t in π/2..A, density k t := by
  rw [integral_form hk,radius_integral hk]
  exact (intervalIntegral.integral_add_adjacent_intervals ((density_cont hk).intervalIntegrable 0 (π/2))
    ((density_cont hk).intervalIntegrable (π/2) A)).symm

/-- Splitting at pi/2 separates a strictly increasing complete drift
from a nonnegative remainder increasing with the modulus. -/
theorem oscillating_seam_drift_bijection {A : ℝ} (hA : π/2≤A) :
    BijOn (seamDrift A) (Ioo (0:ℝ) 1) (Ioi 0) := by
  have lower {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) : H k≤seamDrift A k := by
    rw [split_drift hk]
    have tail := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) hA
      (f:=density k) (fun t _ => div_nonneg (mul_nonneg hk.1.le (sq_nonneg _)) (speed_pos k hk.1 hk.2 t).le)
    linarith
  have inc : StrictMonoOn (seamDrift A) (Ioo (0:ℝ) 1) := by
    intro k hk l hl hkl
    rw [split_drift hk,split_drift hl]
    apply add_lt_add_of_lt_of_le (radius_strictMono hk hl hkl)
    apply intervalIntegral.integral_mono_on hA ((density_cont hk).intervalIntegrable _ _)
      ((density_cont hl).intervalIntegrable _ _)
    intro t _
    unfold density
    apply div_le_div₀ (mul_nonneg hl.1.le (sq_nonneg _)) (mul_le_mul_of_nonneg_right hkl.le (sq_nonneg _))
      (speed_pos l hl.1 hl.2 t)
    apply sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right ((sq_le_sq₀ hk.1.le hl.1.le).mpr hkl.le) (sq_nonneg (sin t))]
  have left : Tendsto (seamDrift A) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' _ _ (g:=fun k : ℝ => A*(2*k))
    · have h : ContinuousAt (fun k : ℝ => A*(2*k)) 0 := by fun_prop
      simpa using h.continuousWithinAt.tendsto (s:=Ioi 0)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with k hk using (show 0<H k from radius_bijection.mapsTo hk).le.trans (lower hk)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with k hk
      have dom : k∈Ioo (0:ℝ) 1 := ⟨hk.1,by linarith [hk.2]⟩
      rw [integral_form dom]
      have upper := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (a:=(0:ℝ)) (b:=A)
        (by linarith [pi_pos]) ((density_cont dom).intervalIntegrable _ _)
        (g:=fun _ => 2*k) intervalIntegrable_const (fun t _ => by
          apply (div_le_iff₀ (speed_pos k dom.1 dom.2 t)).mpr
          have sp := speed_lower k (1/2) t hk.1 hk.2 (by norm_num)
          have half : (1:ℝ)/2≤sqrt (1-(1/2:ℝ)^2) := by apply le_sqrt_of_sq_le; norm_num
          nlinarith [mul_le_mul_of_nonneg_left (half.trans sp) hk.1.le,
            mul_le_mul_of_nonneg_left (sin_sq_le_one t) hk.1.le])
      simpa [mul_assoc,mul_left_comm,mul_comm] using upper
  have right : Tendsto (seamDrift A) (𝓝[<] 1) atTop :=
    tendsto_atTop_mono' _ (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk using lower hk) radius_at_one
  have cont : ContinuousOn (seamDrift A) (Ioo (0:ℝ) 1) := by
    intro k hk
    have h := (hasDerivAt_firstIntegral_modulus_integral k A hk.1 hk.2).continuousAt
    have g := (hasDerivAt_secondIntegral_modulus_integral k A hk.1 hk.2).continuousAt
    exact ((h.sub g).div continuousAt_id hk.1.ne').continuousWithinAt
  exact ⟨fun k hk => (show 0<H k from radius_bijection.mapsTo hk).trans_le (lower hk),inc.injOn,
    isPreconnected_Ioo.intermediate_value_Ioi (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one))
      (le_principal_iff.mpr (Ioo_mem_nhdsLT zero_lt_one)) cont left right⟩

/-- For either sign of the offset and every positive cell, the displayed
V=0 seam equation has exactly one modulus at every nonzero U. -/
theorem oscillating_seam_unique_modulus {ρ U : ℝ} (offset : ρ ∈ Ioo (-(π/2)) (π/2))
    (target : U≠0) (n : ℕ) (cell : 0<n) :
    ∃! k : ℝ, k∈Ioo (0:ℝ) 1 ∧ seamDrift ((n:ℝ)*π+ρ) k / cos ρ = |U| := by
  have one : (1:ℝ)≤n := by exact_mod_cast cell
  have A : π/2≤(n:ℝ)*π+ρ := by nlinarith [mul_le_mul_of_nonneg_right one pi_pos.le,offset.1]
  have cp := cos_pos_of_mem_Ioo offset
  have bij := oscillating_seam_drift_bijection A
  obtain ⟨k,hk,eq⟩ := bij.surjOn (show (abs U)*cos ρ ∈ Ioi 0 from mul_pos (abs_pos.mpr target) cp)
  exact ⟨k,⟨hk,(div_eq_iff cp.ne').mpr eq⟩,fun j hj => bij.injOn hj.1 hk (((div_eq_iff cp.ne').mp hj.2).trans eq.symm)⟩

/-- Construct an actual midpoint and positive half-time in each positive
cell. The midpoint is represented in one full Jacobi period. -/
theorem oscillating_vzero_chart_exists {U W σ : ℝ} (target : U≠0) (sign : σ^2=1)
    (n : ℕ) (cell : 0<n) :
    ∃ (k : ℝ) (hk : k∈Ioo (0:ℝ) 1) (τ p : ℝ),
      let J := core k hk.1 hk.2
      τ∈Ico 0 (4*J.K) ∧ 0<p ∧ |p-2*(n:ℝ)*J.K|<J.K ∧ p=2*(n:ℝ)*J.K+firstIntegral k (arctan (-σ*W)) ∧
      oscillatingChart J σ (τ-p) p=(U,0,W) := by
  let ρ := arctan (-σ*W)
  have offset : ρ ∈ Ioo (-(π/2)) (π/2) := ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩
  let A := (n:ℝ)*π+ρ
  obtain ⟨k,⟨hk,rad⟩,_⟩ := oscillating_seam_unique_modulus offset target n cell
  let J := core k hk.1 hk.2
  let p := firstIntegral k A
  let e := (-1:ℝ)^n
  have ee : e^2=1 := neg_one_pow_sq n
  let c := e*(U/|U|)
  have csq : c^2=1 := by dsimp [c]; rw [mul_pow,ee,div_pow,sq_abs,div_self (pow_ne_zero 2 target),mul_one]
  obtain ⟨τ,⟨phase,hS,hC⟩,_⟩ := signed_phase hk (s:=0) (c:=k*c) (by rw [mul_pow,csq];ring)
  have midS : J.s τ=0 := (mul_eq_zero.mp hS).resolve_left hk.1.ne'
  have midC : J.c τ=c := mul_left_cancel₀ hk.1.ne' hC
  have midD : J.d τ=1 := by have H := J.sd τ; rw [midS] at H; nlinarith [J.d_pos τ]
  have sp : J.s p=e*sin ρ := by
    change sin (amplitude k _ _ (firstIntegral k A))=_
    rw [amplitude_integral,show A=ρ+n*π by dsimp [A];ring,sin_add_nat_mul_pi]
  have cp : J.c p=e*cos ρ := by
    change cos (amplitude k _ _ (firstIntegral k A))=_
    rw [amplitude_integral,show A=ρ+n*π by dsimp [A];ring,cos_add_nat_mul_pi]
  have pos := cos_pos_of_mem_Ioo offset
  have non : e≠0 := by intro z; rw [z] at ee; norm_num at ee
  have dq : p-J.eps p=|U| * cos ρ*k := by
    have H := (div_eq_iff pos.ne').mp rad
    change (p-secondIntegral k A)/k=_ at H
    change p-secondIntegral k (amplitude k _ _ (firstIntegral k A))=_
    rw [amplitude_integral]; exact (div_eq_iff hk.1.ne').mp H
  have time : p=2*n*J.K+firstIntegral k ρ := by
    apply (amplitude_strictMono k hk.1 hk.2).injective
    rw [show 2*n*J.K+firstIntegral k ρ=firstIntegral k ρ+2*n*K k by change 2*n*K k+firstIntegral k ρ=_;ring,
      amplitude_half_turns hk,amplitude_integral]
    rw [amplitude_integral];dsimp [A];ring
  have ap : 0<A := by
    have one : (1:ℝ)≤n := by exact_mod_cast cell
    dsimp [A]; nlinarith [mul_le_mul_of_nonneg_right one pi_pos.le,offset.1,pi_pos]
  have pp := firstIntegral_strictMono k hk.1 hk.2 ap
  rw [firstIntegral_zero] at pp
  have band : |p-2*(n:ℝ)*J.K|<J.K := by
    rw [time,add_sub_cancel_left,abs_lt]
    have negK := integral_half_shift hk (-(π/2))
    rw [show -(π/2)+π=π/2 by ring] at negK
    change K k=firstIntegral k (-(π/2))+2*K k at negK
    change -K k<firstIntegral k ρ ∧ firstIntegral k ρ<K k
    exact ⟨by linarith [firstIntegral_strictMono k hk.1 hk.2 offset.1],
      firstIntegral_strictMono k hk.1 hk.2 offset.2⟩
  refine ⟨k,hk,τ,p,phase,pp,band,time,?_⟩
  change oscillatingChart J σ (τ-p) p=(U,0,W)
  unfold oscillatingChart
  simp only [sub_add_cancel,midC,midS,midD,sp,cp,dq,mul_zero,zero_div,mul_one,Prod.mk.injEq,true_and]
  refine ⟨?_,?_⟩
  · change (abs U * cos ρ*k)*c/(k*(e*cos ρ))=U
    dsimp [c]; field_simp [hk.1.ne',non,pos.ne',(abs_pos.mpr target).ne']
  · have trig : sin ρ/cos ρ= -σ*W := by rw [←tan_eq_sin_div_cos]; exact tan_arctan _
    have sinEq := (div_eq_iff pos.ne').mp trig
    field_simp [non,pos.ne'];rw [sinEq];linear_combination W*cos ρ*sign

end JacobiConcrete.Winding
