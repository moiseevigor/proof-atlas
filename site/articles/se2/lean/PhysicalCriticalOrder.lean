import SE2Conjugate.PhysicalFlipRate
import Mathlib.Data.Sign.Basic

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set Filter JacobiConcrete
open scoped Topology ContDiff

/-- The incomplete second-integral increment of the canonical forward arc. -/
def forwardSecondIncrement (T : Trial) (h : T.Admissible) : ℝ :=
  let H := T.residual_lifts h
  secondIntegral (sqrt T.m) H.choose_spec.choose-secondIntegral (sqrt T.m) H.choose

theorem forward_increment_eq (T : Trial) (adm : T.Admissible) {a b : ℝ}
    (gap : b-a∈Ioo 0 (2*π)) (sa : sqrt T.m*sin a=T.z/T.h) (ca : sqrt T.m*cos a=T.f)
    (sb : sqrt T.m*sin b=T.D/T.h) (cb : sqrt T.m*cos b=T.g) :
    forwardSecondIncrement T adm=secondIntegral (sqrt T.m) b-secondIntegral (sqrt T.m) a := by
  let H := T.residual_lifts adm
  obtain ⟨span,su,cu,sv,cv,_⟩ := H.choose_spec.choose_spec
  have K := (T.modulus_mem adm).1.ne'
  exact second_increment_unique _ span gap (mul_left_cancel₀ K (cu.trans ca.symm))
    (mul_left_cancel₀ K (su.trans sa.symm)) (mul_left_cancel₀ K (cv.trans cb.symm))
    (mul_left_cancel₀ K (sv.trans sb.symm))

def physicalNumerator (I : Trial) (t : ℝ) : ℝ := by
  classical
  let T := angleTrial I t
  exact if h : T.Admissible then regularLevelNumerator T.m T.A (sin (t/2)) T.f
    (cos (t/2)) (sin (t/2-I.θ)) T.g (cos (t/2-I.θ))
    (forwardSecondIncrement T h + 4*I.slopeLevel T.z*Floquet.E (sqrt T.m)) else 0

def levelMultiplier (I : Trial) (t : ℝ) : ℝ :=
  let T := angleTrial I t
  2*T.B*(1-T.m)*Floquet.length (sqrt T.m)

theorem canonical_level_smooth (I : Trial) {t : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (adm : (angleTrial I t).Admissible) :
    ContDiffAt ℝ ∞ (fun q => I.slopeLevel (angleTrial I q).z) t := by
  apply level_chart_regularity (T:=angleTrial I) adm (contDiffAt_const (c:=I.x))
    (contDiffAt_const (c:=I.y)) (contDiffAt_const (c:=I.θ))
  · change ContDiffAt ℝ ∞ (fun q : ℝ => tan (q/2)) t
    simp only [tan_eq_sin_div_cos];fun_prop (disch := exact (cos_pos_of_mem_Ioo ⟨low,high⟩).ne')
  · intro w;exact incomplete_integrals_smooth ((angleTrial I t).modulus_mem adm)

theorem canonical_physical_derivative (I : Trial) {t : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (heading : sin I.θ≠0) (adm : (angleTrial I t).Admissible) :
    HasDerivAt (fun q => I.slopeLevel (angleTrial I q).z)
      (physicalNumerator I t / levelMultiplier I t) t := by
  classical
  let T := angleTrial I t
  let N := fun q => I.slopeLevel (angleTrial I q).z
  obtain ⟨a,b,gap,sa,ca,sb,cb,R⟩ := physical_regular_rate I low high heading adm
  have B : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  have one : 1-T.m≠0 := by linarith only [adm.2.2.2.2]
  have L : Floquet.length (sqrt T.m)≠0 := ((T.residual_range adm).1.trans (T.residual_range adm).2).ne'
  apply ((canonical_level_smooth I low high adm).differentiableAt (by simp)).hasDerivAt.congr_deriv
  apply (eq_div_iff (by unfold levelMultiplier; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) B) one) L)).mpr
  unfold physicalNumerator
  rw [dif_pos adm,forward_increment_eq T adm gap sa ca sb cb,←R]
  unfold levelMultiplier
  ring

theorem multiplier_factors (I : Trial) {t : ℝ} (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    0 < 2*(1-T.m)*Floquet.length (sqrt T.m) ∧ levelMultiplier I t≠0 := by
  intro T
  have B : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  have one : 0<1-T.m := by linarith only [adm.2.2.2.2]
  have L : 0<Floquet.length (sqrt T.m) := (T.residual_range adm).1.trans (T.residual_range adm).2
  exact ⟨by positivity, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) B) one.ne') L.ne'⟩

private theorem multiplier_differentiable (I : Trial) {t : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (adm : (angleTrial I t).Admissible) : DifferentiableAt ℝ (levelMultiplier I) t := by
  let T := angleTrial I
  have zD : DifferentiableAt ℝ (fun q => (T q).z) t := by
    change DifferentiableAt ℝ (fun q : ℝ => tan (q/2)) t
    simp only [tan_eq_sin_div_cos];fun_prop (disch := exact (cos_pos_of_mem_Ioo ⟨low,high⟩).ne')
  have C : DifferentiableAt ℝ (fun q => (T q).C) t := by
    change DifferentiableAt ℝ (fun q => I.x+I.y*(T q).z) t;fun_prop
  have D : DifferentiableAt ℝ (fun q => (T q).D) t := by
    change DifferentiableAt ℝ (fun q => (T q).z*cos I.θ-sin I.θ) t;fun_prop
  have c2 : 2*(T t).C≠0 := mul_ne_zero (by norm_num) adm.1
  have h : DifferentiableAt ℝ (fun q => (T q).h) t := by unfold Trial.h;fun_prop (disch := positivity)
  have B := C.div h (T t).h_pos.ne'
  have M : DifferentiableAt ℝ (fun q => (T q).m) t := by unfold Trial.m;fun_prop (disch := first | exact c2 | positivity)
  have k := M.sqrt adm.2.2.2.1.ne'
  have L := (Floquet.length_derivative ((T t).modulus_mem adm)).1.differentiableAt.comp t k
  exact (((differentiableAt_const (c:=(2:ℝ))).mul B).mul ((differentiableAt_const (c:=(1:ℝ))).sub M)).mul L

/-- At a stationary point the derivative of the multiplier contributes zero. -/
theorem critical_second_rate (I : Trial) {t : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (heading : sin I.θ≠0) (adm : (angleTrial I t).Admissible) :
    let N := fun q => I.slopeLevel (angleTrial I q).z
    deriv N t=0 →
    HasDerivAt (physicalNumerator I) (levelMultiplier I t*deriv (deriv N) t) t := by
  intro N critical
  have az : ContinuousAt (fun q : ℝ => tan (q/2)) t := by
    simp only [tan_eq_sin_div_cos];fun_prop (disch := exact (cos_pos_of_mem_Ioo ⟨low,high⟩).ne')
  have near : ∀ᶠ q in 𝓝 t, (angleTrial I q).Admissible := az (I.slopeDomain_open.mem_nhds adm)
  have angles : ∀ᶠ q in 𝓝 t, q/2∈Ioo (-(π/2)) (π/2) :=
    ((continuous_id.div_const (2:ℝ)).continuousAt) (Ioo_mem_nhds low high)
  have same : physicalNumerator I =ᶠ[𝓝 t] (fun q => levelMultiplier I q*deriv N q) := by
    filter_upwards [near,angles] with q aq ang
    have d := (canonical_physical_derivative I ang.1 ang.2 heading aq).deriv
    have eq := (eq_div_iff (multiplier_factors I aq).2).mp d
    simpa only [mul_comm] using eq.symm
  have N2 : ContDiffAt ℝ 2 N t := (canonical_level_smooth I low high adm).of_le (by decide)
  have N1 := (N2.derivWithin (m:=1) (by decide)).differentiableAt (by decide)
  have h := (multiplier_differentiable I low high adm).hasDerivAt.mul N1.hasDerivAt
  have e := h.congr_of_eventuallyEq same
  simpa only [critical,mul_zero,zero_add] using e

theorem critical_curvature_sign (I : Trial) {t : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (heading : sin I.θ≠0) (adm : (angleTrial I t).Admissible) :
    let N := fun q => I.slopeLevel (angleTrial I q).z
    deriv N t=0 → SignType.sign (deriv (deriv N) t) =
      SignType.sign ((angleTrial I t).B*deriv (physicalNumerator I) t) := by
  intro N critical
  have dh := (critical_second_rate I low high heading adm critical).deriv
  let T := angleTrial I t
  have B : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  have pos := (multiplier_factors I adm).1
  have eq : T.B*deriv (physicalNumerator I) t =
      (T.B^2*(2*(1-T.m)*Floquet.length (sqrt T.m)))*deriv (deriv N) t := by
    rw [dh];unfold levelMultiplier;dsimp only [T,N];ring
  rw [eq,_root_.sign_mul,show SignType.sign (T.B^2*(2*(1-T.m)*Floquet.length (sqrt T.m)))=1 from
    _root_.sign_pos (mul_pos (sq_pos_of_ne_zero B) pos),one_mul]

end SE2Inverse.Trial.Chart
