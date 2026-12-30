import SE2Conjugate.PhysicalMultiplicity
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Constructions.UnitInterval

noncomputable section
namespace JacobiConcrete
open Real Set MeasureTheory Filter
open scoped Topology ContDiff unitInterval
namespace AnalyticElliptic

abbrev PathSpace := C(unitInterval,ℝ)

/-- The sine of the rescaled amplitude as a single continuous-function-valued
analytic map. The fixed path t ↦ it turns scalar rescaling into exponentiation. -/
def sinePath (a : ℝ) : PathSpace := ⟨fun t => sin ((t:ℝ)*a),by fun_prop⟩

theorem sinePath_analytic (a : ℝ) : AnalyticAt ℝ sinePath a := by
  let v : C(unitInterval,ℂ) := ⟨fun t => ((t:ℝ):ℂ)*Complex.I,by fun_prop⟩
  let im := Complex.imCLM.compLeftContinuous ℝ unitInterval
  have E := (NormedSpace.exp_analytic (𝕂:=ℝ) (a • v)).comp (f:=fun b : ℝ => b • v)
    (show AnalyticAt ℝ (fun b : ℝ => b • v) a from analyticAt_id.smul analyticAt_const)
  apply (im.analyticAt _ |>.comp E).congr
  filter_upwards with b
  ext t
  symm
  change sin ((t:ℝ)*b)=(NormedSpace.exp (b • v) t).im
  have ev := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ t) (continuous_eval_const t) (b • v)
  change NormedSpace.exp (b • v) t=NormedSpace.exp ((b • v) t) at ev
  rw [ev,←Complex.exp_eq_exp_ℂ]
  change _=(Complex.exp ((b:ℂ)*(((t:ℝ):ℂ)*Complex.I))).im
  rw [show (b:ℂ)*(((t:ℝ):ℂ)*Complex.I)=((((t:ℝ)*b:ℝ):ℂ)*Complex.I) by push_cast; ring]
  exact (Complex.exp_ofReal_mul_I_im _).symm

/-- Passing from scalars to continuous paths preserves the coefficient norms
and hence the convergence radius of the binomial series. -/
theorem path_binomial_radius (e : ℝ) : 1≤(binomialSeries PathSpace e).radius := by
  have eq : (binomialSeries PathSpace e).radius=(binomialSeries ℝ e).radius := by
    simp only [binomialSeries,FormalMultilinearSeries.radius,FormalMultilinearSeries.ofScalars_norm]
  rw [eq]; exact binomialSeries_radius_ge_one

private theorem unit_ball {E : Type*} [NormedAddCommGroup E] {f : E} (h : ‖f‖<1) :
    f∈Metric.eball (0:E) 1 := by
  rw [mem_eball_zero_iff]
  rw [← ofReal_norm,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _) |>.mpr h

def pathPower (e : ℝ) := (binomialSeries PathSpace e).sum

theorem path_power_analytic (e : ℝ) {v : PathSpace} (hv : ‖v‖<1) :
    AnalyticAt ℝ (pathPower e) v := by
  have rad := path_binomial_radius e
  apply ((binomialSeries PathSpace e).hasFPowerSeriesOnBall (zero_lt_one.trans_le rad)).analyticAt_of_mem
  exact Metric.eball_subset_eball rad (unit_ball hv)

theorem path_power_apply (e : ℝ) {v : PathSpace} (hv : ‖v‖<1) (t : unitInterval) :
    pathPower e v t=(1+v t)^e := by
  have H := (binomialSeries PathSpace e).hasSum
    (Metric.eball_subset_eball (path_binomial_radius e) (unit_ball hv))
  have ev := (ContinuousMap.evalCLM ℝ t).hasSum H
  have point := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=e)).hasSum
    (unit_ball ((v.norm_coe_le_norm t).trans_lt hv))
  simp only [zero_add] at point
  apply HasSum.unique ev
  exact point.congr_fun (fun n => by
    simp only [binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq]; rfl)

def argument (w : ℝ×ℝ) : PathSpace := -(w.1^2 • (sinePath w.2)^2)

theorem argument_small {w : ℝ×ℝ} (hk : w.1∈Ioo (0:ℝ) 1) : ‖argument w‖<1 := by
  apply lt_of_le_of_lt ((ContinuousMap.norm_le _ (sq_nonneg w.1)).mpr ?_) (by nlinarith [hk.1,hk.2])
  intro t
  change |-(w.1^2*sin ((t:ℝ)*w.2)^2)|≤w.1^2
  rw [abs_neg,abs_of_nonneg (by positivity)]
  simpa using mul_le_mul_of_nonneg_left (sin_sq_le_one ((t:ℝ)*w.2)) (sq_nonneg w.1)

def average : PathSpace →L[ℝ] ℝ :=
  (L1.integralCLM (α:=unitInterval) (E:=ℝ) (μ:=volume)).comp (ContinuousMap.toLp 1 volume ℝ)

theorem average_apply (f : PathSpace) : average f=∫ t, f t := by
  let g := ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ f
  change L1.integralCLM g=_
  rw [←L1.integral_eq]
  exact (L1.integral_eq_integral g).trans (integral_congr_ae (ContinuousMap.coeFn_toLp _ f))

theorem rescaled_power_analytic (e : ℝ) {w : ℝ×ℝ} (hk : w.1∈Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (fun p : ℝ×ℝ => p.2*average (pathPower e (argument p))) w := by
  have h : AnalyticAt ℝ argument w :=
    ((analyticAt_fst.pow 2).smul ((sinePath_analytic w.2).comp analyticAt_snd |>.pow 2)).neg
  exact analyticAt_snd.mul ((average.analyticAt _).comp ((path_power_analytic e (argument_small hk)).comp h))

theorem rescaled_power_eq (e : ℝ) {k a : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    a*average (pathPower e (argument (k,a)))=∫ t in (0:ℝ)..a, (1-k^2*sin t^2)^e := by
  rw [average_apply]
  have eq (t : unitInterval) : pathPower e (argument (k,a)) t=(1-k^2*sin ((t:ℝ)*a)^2)^e := by
    rw [path_power_apply e (argument_small hk)]; rfl
  simp_rw [eq]
  rw [integral_subtype (s:=Icc (0:ℝ) 1) measurableSet_Icc (fun t : ℝ => (1-k^2*sin (t*a)^2)^e),integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
  have H := intervalIntegral.smul_integral_comp_mul_right (a:=(0:ℝ)) (b:=1) (fun u : ℝ => (1-k^2*sin u^2)^e) a
  simp only [zero_mul,one_mul] at H
  exact H

/-- The two exponents give the incomplete first and second kinds on the
entire real-amplitude axis for every interior rotating modulus. -/
theorem incomplete_analytic {w : ℝ×ℝ} (hk : w.1∈Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (fun p : ℝ×ℝ => firstIntegral p.1 p.2) w ∧
    AnalyticAt ℝ (fun p : ℝ×ℝ => secondIntegral p.1 p.2) w := by
  have dom : ∀ᶠ p : ℝ×ℝ in 𝓝 w, p.1∈Ioo (0:ℝ) 1 := continuousAt_fst (Ioo_mem_nhds hk.1 hk.2)
  constructor
  · apply (rescaled_power_analytic (-(1/2)) hk).congr
    filter_upwards [dom] with p hp
    rw [rescaled_power_eq _ hp]
    exact intervalIntegral.integral_congr fun t _ => by
      rw [rpow_neg (radicand_pos p.1 hp.1 hp.2 t).le,←sqrt_eq_rpow]
      simp [weight,speed,one_div]
  · apply (rescaled_power_analytic (1/2) hk).congr
    filter_upwards [dom] with p hp
    rw [rescaled_power_eq _ hp]
    exact intervalIntegral.integral_congr fun t _ => (sqrt_eq_rpow _).symm

end AnalyticElliptic
end JacobiConcrete

namespace SE2Inverse.Trial
open Set JacobiConcrete

theorem physical_level_analytic {w : ℝ×TargetCoords} (ha : (coordinateTrial w).Admissible) :
    AnalyticAt ℝ coordinateLevel w :=
  coordinate_level_analytic ha (fun _ => AnalyticElliptic.incomplete_analytic ((coordinateTrial w).modulus_mem ha))

end SE2Inverse.Trial
namespace SE2Inverse.TargetFamily
open Set JacobiConcrete
variable {P : Type*} [TopologicalSpace P] [CompactSpace P] (F : TargetFamily P)

theorem signed_positive_slope_count :
    ∃ C : ℕ, ∀ p : P, {u : Bool×ℝ | ∃ n, ((u.2,(u.1,p)),n)∈F.signed.roots}.encard≤C :=
  F.signed_uniform_of_primitives (fun _ hk _ => AnalyticElliptic.incomplete_analytic hk)

/-- Canonical sources with positive actual cell, defined by the signed
physical endpoint alone. No slope equation or transverse guard is imposed. -/
def positiveSources (p : P) := {u : Bool×Source |
  let s := u.2
  let J := core s.k s.modulus_mem.1 s.modulus_mem.2
  let E := J.toJacobiFull
  let σ : ℝ := if u.1 then -1 else 1
  0<J.periodCount s.t ∧ E.endpointX σ s.ψ s.t=F.x p ∧ E.endpointY σ s.ψ s.t=F.y p ∧
    E.endpointTheta s.ψ s.t=F.θ p}

def sourceSlope (u : Bool×Source) : Bool×ℝ :=
  (u.1,Real.tan ((full u.2.k u.2.modulus_mem.1 u.2.modulus_mem.2).rotationAngle u.2.ψ))

omit [CompactSpace P] in
theorem physical_source_hits (p : P) {u : Bool×Source} (hu : u∈F.positiveSources p) :
    u.2.hits (F.signed.trial ((sourceSlope u).2,(u.1,p))) := by
  let s := u.2
  let J := core s.k s.modulus_mem.1 s.modulus_mem.2
  let E := J.toJacobiFull
  let σ : ℝ := if u.1 then -1 else 1
  obtain ⟨_,hx,hy,ht⟩ := hu
  change E.endpointX σ s.ψ s.t=F.x p at hx
  change E.endpointY σ s.ψ s.t=F.y p at hy
  change E.endpointTheta s.ψ s.t=F.θ p at ht
  have B : J.transverse s.ψ s.t≠0 := by
    intro zero
    have hh := (J.seam_half_heading s.ψ s.t zero (ht ▸ F.nonzero p)).2.2
    have angle : F.θ p/2=E.rotationAngle s.ψ := by linarith
    obtain ⟨X,Y⟩ := J.endpoint_components σ s.ψ s.t
    apply F.seam p
    rw [angle,←hx,←hy,X,Y,zero]; ring
  have plus : E.endpointX 1 s.ψ s.t=F.signed.x (u.1,p) ∧ E.endpointY 1 s.ψ s.t=F.signed.y (u.1,p) := by
    cases h : u.1
    · simpa [signed,σ,h] using And.intro hx hy
    · have neg := (J.inverse_sign s.ψ s.t (F.x p) (F.y p) (F.θ p)).mp
        ⟨by simpa [σ,h] using hx,by simpa [σ,h] using hy,ht⟩
      simpa [signed] using And.intro neg.1 neg.2.1
  exact ⟨plus.1.symm,plus.2.symm,ht.symm,rfl,B⟩

omit [CompactSpace P] in
theorem signed_source_injection (p : P) : Set.InjOn sourceSlope (F.positiveSources p) := by
  rintro ⟨b,s⟩ hs ⟨c,r⟩ hr eq
  have bc : b=c := congrArg Prod.fst eq
  subst c
  have h := F.physical_source_hits p hs
  have g := F.physical_source_hits p hr
  have sl := congrArg Prod.snd eq
  rw [←sl] at g
  exact Prod.ext rfl (Trial.unique_source (F.signed.nonzero (b,p)) h g)

theorem uniform_positive_sources :
    ∃ B : ℕ, ∀ p : P, (F.positiveSources p).encard≤B := by
  obtain ⟨B,hB⟩ := F.signed_positive_slope_count
  refine ⟨B,fun p => le_trans (encard_le_encard_of_injOn ?_ (F.signed_source_injection p)) (hB p)⟩
  intro u hu
  let s := u.2
  let n := (core s.k s.modulus_mem.1 s.modulus_mem.2).periodCount s.t
  let w := (((sourceSlope u).2,(u.1,p)),n)
  have hits := F.physical_source_hits p hu
  refine ⟨n,(F.signed.root_iff_source w).mpr ⟨hu.1,⟨s,⟨hits,rfl⟩,?_⟩⟩⟩
  intro r hr
  exact Trial.unique_source (F.signed.nonzero (u.1,p)) hr.1 hits

end SE2Inverse.TargetFamily
