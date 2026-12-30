import SE2Conjugate.FixedCellPrefactor

noncomputable section
namespace SE2Inverse.Boundary
open Real Set Filter JacobiConcrete JacobiConcrete.Seam
open scoped Topology

/-- Rationalizing the speed difference bounds the second integral
remainder by the deficit times the complete first integral. -/
theorem second_integral_log_bound {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    Floquet.E (sqrt m)-1 ≤ (1-m)*K (sqrt m) := by
  let k := sqrt m
  have hk : k ∈ Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hm.1,by simpa [k] using sqrt_lt_sqrt hm.1.le hm.2⟩
  have cmp (t : ℝ) (ht : t∈Icc 0 (π/2)) : speed k t ≤ cos t+(1-m)*weight k t := by
    have d := speed_pos k hk.1 hk.2 t
    have ds : speed k t^2=1-m*sin t^2 := by rw [speed,sq_sqrt (radicand_pos k hk.1 hk.2 t).le,show k^2=m from sq_sqrt hm.1.le]
    have cc := cos_nonneg_of_mem_Icc (show t∈Icc (-(π/2)) (π/2) from ⟨by linarith [ht.1,pi_pos],ht.2⟩)
    have low : cos t ≤ speed k t := by nlinarith [sin_sq_add_cos_sq t,mul_nonneg (sub_nonneg.mpr hm.2.le) (sq_nonneg (sin t))]
    unfold weight
    rw [mul_one_div,←sub_le_iff_le_add']
    apply (le_div_iff₀ d).2
    nlinarith only [ds,sin_sq_add_cos_sq t,mul_le_mul_of_nonneg_left low cc,
      mul_nonneg (sub_nonneg.mpr hm.2.le) (sub_nonneg.mpr (sin_sq_le_one t))]
  have h := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (by positivity : 0≤π/2)
    ((speed_continuous k).intervalIntegrable _ _)
    ((continuous_cos.add (continuous_const.mul (weight_continuous k hk.1 hk.2))).intervalIntegrable _ _) cmp
  change (∫ t in (0:ℝ)..π/2, speed k t) ≤ ∫ t in (0:ℝ)..π/2, cos t+(1-m)*weight k t at h
  rw [intervalIntegral.integral_add (f:=cos) (g:=fun t => (1-m)*weight k t) (continuous_cos.intervalIntegrable _ _) ((continuous_const.mul (weight_continuous k hk.1 hk.2)).intervalIntegrable _ _)] at h
  simp [intervalIntegral.integral_const_mul] at h
  change secondIntegral k (π/2)-1≤(1-m)*K k
  unfold secondIntegral K firstIntegral;linarith

/-- A logarithmic derivative bound integrates to the sharp order
(1-m)|log(1-m)| for the regular part of the elliptic drift. -/
theorem drift_endpoint_log_error :
    ∃ B>0, ∀ᶠ m in 𝓝[<] (1:ℝ), |cellDrift m-(2*log (16/(1-m))-4)|≤B*((1-m)*|log (1-m)|) := by
  let M := |driftEndpoint|+8
  let H := fun m : ℝ => driftRemainder m+(1-m)*(M+1-log (1-m))
  have mono : AntitoneOn H (Ioo (0:ℝ) 1) := by
    have rate (m : ℝ) (hm : m∈Ioo (0:ℝ) 1) : HasDerivAt H
        (2*(Floquet.E (sqrt m)-1)/(1-m)-M+log (1-m)) m := by
      have dm := (hasDerivAt_const m (1:ℝ)).sub (hasDerivAt_id' m)
      have lg := dm.log (sub_pos.mpr hm.2).ne'
      apply (((drift_derivative hm).add (lg.const_mul 2)).add (dm.mul (lg.const_sub (M+1)))).congr_deriv
      simp only [Pi.sub_apply,zero_sub]
      field_simp [show 1-m≠0 from (sub_pos.mpr hm.2).ne'];ring
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact fun m hm => (rate m hm).continuousAt.continuousWithinAt
    · exact fun m hm => (rate m (interior_subset hm)).differentiableAt.differentiableWithinAt
    · intro m hh
      have hm := interior_subset hh
      rw [(rate m hm).deriv]
      have r := (drift_endpoint_error hm).1
      change 0≤driftEndpoint-(4*(K (sqrt m)-Floquet.E (sqrt m))+2*log (1-m)) at r
      have e := (second_integral_error hm).2
      have u : sqrt (1-m)≤1 := by nlinarith [sq_sqrt (sub_pos.mpr hm.2).le,hm.1,sqrt_nonneg (1-m)]
      have b : 2*(Floquet.E (sqrt m)-1)/(1-m)≤2*K (sqrt m) :=
        (div_le_iff₀ (sub_pos.mpr hm.2)).mpr (by linarith [second_integral_log_bound hm])
      dsimp [M];linarith [le_abs_self driftEndpoint,abs_nonneg driftEndpoint]
  have dom := Ioo_mem_nhdsLT (a:=(0:ℝ)) (b:=1) zero_lt_one
  have idlim : Tendsto (fun m : ℝ => m) (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have dlim := (tendsto_const_nhds (x:=(1:ℝ))).sub idlim
  have prodlim : Tendsto (fun m : ℝ => (1-m)*log (1-m)) (𝓝[<] 1) (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul dlim.sqrt : Tendsto (fun m : ℝ => 2*sqrt (1-m)) (𝓝[<] 1) (𝓝 0))
    filter_upwards [dom] with m hm
    have hd : 1-m∈Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hm.2,by linarith [hm.1]⟩
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hd.1]
    have y := Trial.fixed_cell_log_envelope hd
    nlinarith only [mul_le_mul_of_nonneg_left y (sqrt_nonneg (1-m)),congrArg (fun z => z*|log (1-m)|) (sq_sqrt hd.1.le)]
  have lim : Tendsto H (𝓝[<] 1) (𝓝 driftEndpoint) := by
    have hl := drift_endpoint_limit.add ((dlim.mul_const (M+1)).sub prodlim)
    simpa [H,mul_sub] using hl
  refine ⟨M+2,by dsimp [M];positivity,?_⟩
  filter_upwards [dom,Ioo_mem_nhdsLT (show 1-exp (-1)<1 by linarith [exp_pos (-1)])] with m hm near
  have hi : driftEndpoint≤H m := by
    apply le_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsLT hm.2] with z hz using mono hm ⟨hm.1.trans hz.1,hz.2⟩ hz.1.le
  have err := (drift_endpoint_error hm).1
  have val : 2*log 16-4=driftEndpoint := by
    rw [drift_endpoint_exact,show (16:ℝ)=2^4 by norm_num,log_pow];ring
  have eq : cellDrift m-(2*log (16/(1-m))-4)=driftRemainder m-driftEndpoint := by
    rw [log_div (by norm_num) (sub_pos.mpr hm.2).ne',←val];unfold driftRemainder;ring
  have lg : log (1-m)≤ -1 := by
    rw [←log_exp (-1)];exact log_le_log (sub_pos.mpr hm.2) (by linarith [near.1])
  rw [eq,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith : log (1-m)≤0)]
  change driftEndpoint≤driftRemainder m+(1-m)*(M+1-log (1-m)) at hi
  have big : M+1≤(M+1)*(-log (1-m)) := by
    have pos : 0≤M+1 := by dsimp [M];positivity
    nlinarith [mul_nonneg pos (show 0≤ -log (1-m)-1 by linarith)]
  nlinarith only [hi,mul_le_mul_of_nonneg_left big (sub_pos.mpr hm.2).le]
end SE2Inverse.Boundary
