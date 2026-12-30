import SE2Conjugate.SmallModulusProfile
import SE2Conjugate.OuterCriticalProfile
import SE2Conjugate.AnalyticElliptic
import SE2Conjugate.LevelIntegralRates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set MeasureTheory AnalyticElliptic
open scoped unitInterval Topology

def normalizedArc (m p q : ℝ) :=
  ∫ u in p..q, sin u^2 / sqrt (1-m*sin u^2)

def normalizedLength (m : ℝ) := 4*normalizedArc m 0 (π/2)

private def pathArgument (w : ℝ×ℝ) : PathSpace := -(w.1 • (sinePath w.2)^2)

private theorem argument_bound {w : ℝ×ℝ} (hm : |w.1|<1) : ‖pathArgument w‖<1 := by
  apply lt_of_le_of_lt ((ContinuousMap.norm_le _ (abs_nonneg w.1)).mpr ?_) hm
  intro t
  change |-(w.1*sin ((t:ℝ)*w.2)^2)|≤|w.1|
  rw [abs_neg,abs_mul,abs_of_nonneg (sq_nonneg (sin ((t:ℝ)*w.2)))]
  exact mul_le_of_le_one_right (abs_nonneg _) (sin_sq_le_one _)

private theorem arc_rad_pos {m : ℝ} (hm : |m|<1) (t : ℝ) : 0<1-m*sin t^2 := by
  have H := mul_le_mul_of_nonneg_right (le_abs_self m) (sq_nonneg (sin t))
  have U := mul_le_of_le_one_right (abs_nonneg m) (sin_sq_le_one t)
  linarith

private theorem arc_cont {m : ℝ} (hm : |m|<1) :
    Continuous (fun t => sin t^2 / sqrt (1-m*sin t^2)) := by
  exact (continuous_sin.pow 2).div (by fun_prop) (fun x => (sqrt_pos.mpr (arc_rad_pos hm x)).ne')

private def arcPath (w : ℝ×ℝ) := (sinePath w.2)^2 * pathPower (-(1/2)) (pathArgument w)

/-- Integrate on a fixed unit interval in the squared modulus coordinate.
The binomial series has a uniform norm bound even through zero modulus. -/
theorem normalized_primitive_analytic {w : ℝ×ℝ} (hm : |w.1|<1) :
    AnalyticAt ℝ (fun x : ℝ×ℝ => normalizedArc x.1 0 x.2) w := by
  have S := (sinePath_analytic w.2).comp (analyticAt_snd (𝕜:=ℝ) (p:=w))
  have V : AnalyticAt ℝ pathArgument w := (analyticAt_fst.smul (S.pow 2)).neg
  have P : AnalyticAt ℝ arcPath w := (S.pow 2).mul ((path_power_analytic _ (argument_bound hm)).comp V)
  apply (analyticAt_snd.mul ((average.analyticAt _).comp P)).congr
  have near : ∀ᶠ x : ℝ×ℝ in 𝓝 w, |x.1|<1 := continuousAt_fst.abs (Iio_mem_nhds hm)
  filter_upwards [near] with x hx
  change x.2*average (arcPath x)=_
  rw [average_apply]
  have eq (t : unitInterval) : arcPath x t=sin ((t:ℝ)*x.2)^2/sqrt (1-x.1*sin ((t:ℝ)*x.2)^2) := by
    change sin ((t:ℝ)*x.2)^2 * pathPower _ (pathArgument x) t=_
    rw [path_power_apply _ (argument_bound hx)]
    change sin _^2*(1+ -(x.1*sin _^2))^(-(1/2):ℝ)=_
    rw [←sub_eq_add_neg,rpow_neg (arc_rad_pos hx _).le,←sqrt_eq_rpow,div_eq_mul_inv]
  simp_rw [eq]
  rw [integral_subtype (s:=Icc (0:ℝ) 1) measurableSet_Icc
    (fun t : ℝ => sin (t*x.2)^2/sqrt (1-x.1*sin (t*x.2)^2)),integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le zero_le_one]
  simpa [normalizedArc] using intervalIntegral.smul_integral_comp_mul_right (a:=(0:ℝ)) (b:=1)
    (fun t => sin t^2/sqrt (1-x.1*sin t^2)) x.2

/-- Joint analyticity in the squared modulus and both endpoints, including
coincident endpoints and reversed integration limits. -/
theorem normalized_arc_analytic {w : ℝ×ℝ×ℝ} (hm : |w.1|<1) :
    AnalyticAt ℝ (fun x : ℝ×ℝ×ℝ => normalizedArc x.1 x.2.1 x.2.2) w := by
  have P (i : ℝ×ℝ×ℝ → ℝ) (hi : AnalyticAt ℝ i w) :
      AnalyticAt ℝ (fun x => normalizedArc x.1 0 (i x)) w :=
    (normalized_primitive_analytic (w:=(w.1,i w)) hm).comp (f:=fun x : ℝ×ℝ×ℝ => (x.1,i x)) (analyticAt_fst.prod hi)
  apply ((P _ (analyticAt_snd.comp analyticAt_snd)).sub (P _ (analyticAt_fst.comp analyticAt_snd))).congr
  filter_upwards [continuousAt_fst.abs (Iio_mem_nhds hm)] with x hx
  have C := arc_cont hx
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (C.intervalIntegrable 0 x.2.1) (C.intervalIntegrable x.2.1 x.2.2)).symm

theorem normalized_length_at_zero : normalizedLength 0=π := by
  simp [normalizedLength,normalizedArc,integral_sin_sq]
  ring

/-- The incomplete elliptic difference has exactly the factor m. -/
theorem physical_arc_factor {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) (p q : ℝ) :
    SE2Inverse.Trial.Chart.shortPrimitive m q-SE2Inverse.Trial.Chart.shortPrimitive m p =
      m*normalizedArc m p q := by
  have h := abs_of_pos hm.1
  have C := arc_cont (h.symm ▸ hm.2)
  have prim (t : ℝ) : SE2Inverse.Trial.Chart.shortPrimitive m t=m*normalizedArc m 0 t := by
    have cs : Continuous (speed (sqrt m)) := by unfold speed;fun_prop
    have np (x : ℝ) : 0<speed (sqrt m) x := by
      unfold speed;rw [sq_sqrt hm.1.le];exact sqrt_pos.mpr (arc_rad_pos (h.symm ▸ hm.2) x)
    have cw : Continuous (weight (sqrt m)) := continuous_const.div cs (fun x => (np x).ne')
    unfold SE2Inverse.Trial.Chart.shortPrimitive firstIntegral secondIntegral normalizedArc
    rw [←intervalIntegral.integral_sub (cw.intervalIntegrable _ _) (cs.intervalIntegrable _ _),
      ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    unfold weight
    have rad : speed (sqrt m) x^2=1-m*sin x^2 := by
      unfold speed;rw [sq_sqrt hm.1.le,Real.sq_sqrt (arc_rad_pos (h.symm ▸ hm.2) x).le]
    change 1/speed (sqrt m) x-speed (sqrt m) x=m*(sin x^2/sqrt (1-m*sin x^2))
    rw [show sqrt (1-m*sin x^2)=speed (sqrt m) x by simp [speed,hm.1.le]]
    field_simp [(np x).ne'];linarith only [rad]
  rw [prim,prim,←mul_sub]
  congr 1
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (C.intervalIntegrable 0 p) (C.intervalIntegrable p q)).symm


theorem physical_length_factor {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    Floquet.length (sqrt m)=m*normalizedLength m := by
  have H := physical_arc_factor hm 0 (π/2)
  change 4*(firstIntegral (sqrt m) (π/2)-secondIntegral (sqrt m) (π/2))=_
  simp [SE2Inverse.Trial.Chart.shortPrimitive,firstIntegral,secondIntegral] at H
  unfold normalizedLength firstIntegral secondIntegral
  linear_combination 4*H

/-- The denominator of the regularized level is analytic and nonzero near zero. -/
theorem normalized_length_analytic {m : ℝ} (hm : |m|<1) : AnalyticAt ℝ normalizedLength m := by
  have H := (normalized_primitive_analytic (w:=(m,π/2)) hm).comp
    (f:=fun t : ℝ => (t,π/2)) (analyticAt_id.prod analyticAt_const)
  exact analyticAt_const.mul H

private theorem analytic_sqrt_pos {f : ℝ → ℝ} {x : ℝ} (h : AnalyticAt ℝ f x) (p : 0<f x) :
    AnalyticAt ℝ (fun t => sqrt (f t)) x := by
  have a : AnalyticAt ℝ (fun t => exp (log (f t)/2)) x := by fun_prop (disch := assumption)
  apply a.congr
  filter_upwards [h.continuousAt.eventually (Ioi_mem_nhds p)] with t ht
  have sq : exp (log (f t)/2)^2=f t := by
    rw [←Real.exp_nat_mul];convert Real.exp_log (show 0<f t from ht) using 2;push_cast;ring
  exact (Real.sqrt_sq (Real.exp_pos _).le).symm.trans (congrArg sqrt sq)

def endpointSpeed (p m : ℝ) := sqrt (1-m*sin p^2)
def arcAt (p q m : ℝ) := normalizedArc m p q

private theorem arcAt_analytic (p q : ℝ) {m : ℝ} (hm : |m|<1) : AnalyticAt ℝ (arcAt p q) m :=
  (normalized_arc_analytic (w:=(m,p,q)) hm).comp (f:=fun t : ℝ => (t,p,q))
    (analyticAt_id.prod analyticAt_const)

private theorem speed_analytic (p : ℝ) {m : ℝ} (hm : |m|<1) : AnalyticAt ℝ (endpointSpeed p) m :=
  analytic_sqrt_pos (by fun_prop) (arc_rad_pos hm p)

/-- Coefficients (constant, linear, quadratic divided by m) of the physical
critical equation in the scaled target, in endpoint amplitude coordinates. -/
def centralCoefficients (p q m : ℝ) : ℝ×ℝ×ℝ :=
  let b := cos p-cos q
  let d₀ := endpointSpeed p m
  let d₁ := endpointSpeed q m
  let u := (cos p*sin q*d₁-cos q*sin p*d₀)/b
  let v := cos p*cos q/b
  let t := (sin q*d₁-sin p*d₀)/(2*b)
  let f₀ := sin p^2/d₀
  let f₁ := sin q^2/d₁
  let γ := f₁*(cos q*d₁/2-sin q*t)-f₀*(cos p*d₀/2-sin p*t)
  let δ := (f₀*sin p*cos q-f₁*sin q*cos p)/(2*b)
  let J := arcAt p q m
  let Jm := deriv (arcAt p q) m
  let L := normalizedLength m
  let Lm := deriv normalizedLength m
  (L*(b/2-m*u*Jm-γ)+m*u*J*Lm,
   L*(-u-m^2*v*Jm-m*δ)-m*(u-m*v*J)*Lm, -v*(L+m*Lm))

theorem central_coefficients_analytic (p q : ℝ) {m : ℝ} (hm : |m|<1) :
    AnalyticAt ℝ (centralCoefficients p q) m := by
  have h₀ := speed_analytic p hm
  have h₁ := speed_analytic q hm
  have nz₀ : endpointSpeed p m≠0 := (sqrt_pos.mpr (arc_rad_pos hm p)).ne'
  have nz₁ : endpointSpeed q m≠0 := (sqrt_pos.mpr (arc_rad_pos hm q)).ne'
  have hj := arcAt_analytic p q hm
  have hl := normalized_length_analytic hm
  unfold centralCoefficients
  apply AnalyticAt.prod _ (AnalyticAt.prod _ _) <;> fun_prop (disch := assumption)

theorem central_coefficients_limit (p q : ℝ) :
    (centralCoefficients p q 0).2.1= -π*sin (q-p)/(cos p-cos q) ∧
    (centralCoefficients p q 0).2.2= -π*(cos p*cos q)/(cos p-cos q) := by
  constructor <;> simp [centralCoefficients,endpointSpeed,normalized_length_at_zero,sin_sub] <;> ring

/-- The explicit outer root of the physical coefficient polynomial extends
analytically through m=0 and takes the unscaled target value of the manuscript. -/
theorem analytic_outer_target {p q : ℝ} (sep : 0<cos p-cos q)
    (opp : cos p*cos q<0) (arc : 0<sin (q-p)) :
    let a := fun m => (centralCoefficients p q m).1
    let b := fun m => (centralCoefficients p q m).2.1
    let g := fun m => (centralCoefficients p q m).2.2
    let A := fun m => (-b m+sqrt (b m^2-4*m*g m*a m))/(2*g m)
    AnalyticAt ℝ A 0 ∧ A 0=outerScale p q ∧
      ∀ᶠ m in 𝓝 0, m*a m+b m*A m+g m*(A m)^2=0 := by
  intro a b g A
  have H := central_coefficients_analytic p q (m:=0) (by norm_num)
  have ⟨B,G⟩ := central_coefficients_limit p q
  change b 0=_ at B
  change g 0=_ at G
  have bn : b 0<0 := B ▸ div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) arc) sep
  have gp : 0<g 0 := G ▸ div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr pi_pos) opp) sep
  obtain ⟨reg,at0,root⟩ := outer_root_analytic (analyticAt_fst.comp H)
    (analyticAt_fst.comp (analyticAt_snd.comp H)) (analyticAt_snd.comp (analyticAt_snd.comp H)) bn gp
  refine ⟨reg,at0.trans ?_,root⟩
  change -b 0/g 0=_
  rw [B,G];unfold outerScale;field_simp [pi_ne_zero,sep.ne',opp.ne]

/-- For positive modulus the derivative of J along a moving pair of
endpoints splits into one modulus derivative and two endpoint terms. -/
theorem normalized_arc_rate {z p q : ℝ → ℝ} {md v₀ v₁ t : ℝ}
    (hm : z t ∈ Ioo (0:ℝ) 1) (dz : HasDerivAt z md t)
    (dp : HasDerivAt p v₀ t) (dq : HasDerivAt q v₁ t) :
    let f := fun φ => sin φ^2/endpointSpeed φ (z t)
    HasDerivAt (fun w => normalizedArc (z w) (p w) (q w))
      (md*deriv (arcAt (p t) (q t)) (z t)+f (q t)*v₁-f (p t)*v₀) t := by
  intro f
  let Q := fun m a b => (SE2Inverse.Trial.Chart.shortPrimitive m b-
      SE2Inverse.Trial.Chart.shortPrimitive m a)/m
  have eqn {m : ℝ} (h : m∈Ioo (0:ℝ) 1) (a b : ℝ) : normalizedArc m a b=Q m a b := by
    dsimp [Q];rw [physical_arc_factor h];field_simp [h.1.ne']
  have fixed := finite_integral_rate (z:=fun m : ℝ => m) (φ₀:=fun _ => p t) (φ₁:=fun _ => q t)
    hm (hasDerivAt_id' (z t)) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
  have moving := finite_integral_rate hm dz dp dq
  have ef : arcAt (p t) (q t) =ᶠ[𝓝 (z t)] fun m => Q m (p t) (q t) := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with m h using eqn h _ _
  have em : (fun w => normalizedArc (z w) (p w) (q w)) =ᶠ[𝓝 t] fun w => Q (z w) (p w) (q w) := by
    filter_upwards [dz.continuousAt.eventually (Ioo_mem_nhds hm.1 hm.2)] with w h using eqn h _ _
  have d := fixed.congr_of_eventuallyEq ef
  apply (moving.congr_of_eventuallyEq em).congr_deriv
  rw [d.deriv]
  dsimp only [f,endpointSpeed,speed]
  rw [sq_sqrt hm.1.le]
  ring

/-- On the regular rotating chart the normalized expression is exactly the
physical unwrapped level after dividing numerator and period by mM. -/
theorem physical_normalized_level {m M A : ℝ} (hm : m*M ∈ Ioo (0:ℝ) 1) (p q : ℝ) :
    (m*A-(SE2Inverse.Trial.Chart.shortPrimitive (m*M) q-
      SE2Inverse.Trial.Chart.shortPrimitive (m*M) p))/Floquet.length (sqrt (m*M)) =
    (A/M-normalizedArc (m*M) p q)/normalizedLength (m*M) := by
  rw [physical_arc_factor hm,physical_length_factor hm]
  have nz := mul_ne_zero_iff.mp hm.1.ne'
  by_cases zero : normalizedLength (m*M)=0
  · simp [zero]
  · field_simp [nz.1,nz.2,zero]

/-- Lift an endpoint angle relative to the central direction, which keeps
the arctangent denominator equal to one at the center. -/
private def localPhase (p R T : ℝ) :=
  p+arctan ((cos p*T-sin p*R)/(cos p*R+sin p*T))

private theorem localPhase_center (p : ℝ) : localPhase p (cos p) (sin p)=p := by
  simp [localPhase,mul_comm (cos p) (sin p)]

/-- The normalized fixed-target level for positive squared modulus, in the
local lifts of the endpoints based at p and q. -/
def fixedTargetLevel (p q m X w : ℝ) :=
  let k := sqrt m
  let b := cos p-cos q
  let C := cos (k*w/2)
  let T := sin (k*w/2)/k
  let h := fun φ => sin φ*C+endpointSpeed φ m*T
  let B := b*C-k^2*X*T
  let R := ((h q)^2-(h p)^2+B^2)/(2*B)
  let M := (h p)^2+R^2
  ((X*C+b*T)/M-normalizedArc (m*M) (localPhase p R (h p)) (localPhase q (R-B) (h q)))/
    normalizedLength (m*M)

/-- The polynomial has the central derivative of the reconstructed physical
level as its value, up to the square of the normalized period. -/
theorem fixed_target_polynomial {p q m : ℝ} (hm : m∈Ioo (0:ℝ) 1) (hb : cos p-cos q≠0)
    (hl : normalizedLength m≠0) (X : ℝ) :
    let c := centralCoefficients p q m
    normalizedLength m^2*deriv (fixedTargetLevel p q m X) 0=
      branchPolynomial c.1 c.2.1 (m*c.2.2) X := by
  let k := sqrt m
  let b := cos p-cos q
  let d := fun φ => endpointSpeed φ m
  let C := fun w : ℝ => cos (k*w/2)
  let T := fun w : ℝ => sin (k*w/2)/k
  let h := fun φ w => sin φ*C w+d φ*T w
  let B := fun w => b*C w-k^2*X*T w
  let U := fun w => X*C w+b*T w
  let R := fun w => ((h q w)^2-(h p w)^2+(B w)^2)/(2*B w)
  let M := fun w => (h p w)^2+(R w)^2
  let P := fun w => localPhase p (R w) (h p w)
  let Q := fun w => localPhase q (R w-B w) (h q w)
  let v := (sin q*d q-sin p*d p+m*X*cos q)/(2*b)
  let D := sin p*d p+2*cos p*v
  let E := fun w => normalizedArc (m*M w) (P w) (Q w)
  have kp : 0<k := sqrt_pos.mpr hm.1
  have sq : k^2=m := sq_sqrt hm.1.le
  have rates (φ : ℝ) := finite_target_rates kp.ne' (sin φ) (d φ) b X
  have dh (φ : ℝ) : HasDerivAt (h φ) (d φ/2) 0 := (rates φ).1
  have db : HasDerivAt B (-m*X/2) 0 := sq ▸ (rates p).2.1
  have du : HasDerivAt U (b/2) 0 := (rates p).2.2
  have h0 (φ : ℝ) : h φ 0=sin φ := by simp [h,C,T]
  have b0 : B 0=b := by simp [B,C,T]
  obtain ⟨r0,dr,dm⟩ := finite_mass_rate (sin_sq_add_cos_sq p) (sin_sq_add_cos_sq q)
    (b:=b) rfl hb (h0 p) (h0 q) b0 (dh p) (dh q) db
  change R 0=cos p at r0
  change HasDerivAt R v 0 at dr
  change HasDerivAt M D 0 at dm
  have s0 : R 0-B 0=cos q := by rw [r0,b0];dsimp [b];ring
  have m0 : M 0=1 := by dsimp only [M];rw [r0,h0,sin_sq_add_cos_sq]
  have p0 : P 0=p := by dsimp only [P];rw [r0,h0,localPhase_center]
  have q0 : Q 0=q := by dsimp only [Q];rw [s0,h0,localPhase_center]
  have dp := finite_phase_rate r0 (h0 p) dr (dh p)
  have dq := finite_phase_rate s0 (h0 q) (dr.sub db) (dh q)
  have domain : m*M 0∈Ioo (0:ℝ) 1 := by simpa [m0] using hm
  have de := normalized_arc_rate (z:=fun w => m*M w) (t:=0) domain (dm.const_mul m)
    (show HasDerivAt P _ 0 from dp) (show HasDerivAt Q _ 0 from dq)
  let f := fun φ => sin φ^2/d φ
  let Γ := f q*(cos q*(d q/2)-sin q*(v- -m*X/2))-f p*(cos p*(d p/2)-sin p*v)
  have rate : HasDerivAt E (m*D*deriv (arcAt p q) m+Γ) 0 := by
    apply de.congr_deriv
    dsimp only
    rw [m0,mul_one,p0,q0]
    dsimp [Γ,f,d];ring
  have out := finite_level_derivative (show U 0=X by simp [U,C,T]) m0 dm du rate
    (normalized_length_analytic (m:=m) (by simpa [abs_of_pos hm.1] using hm.2)).differentiableAt.hasDerivAt hl
  change normalizedLength m^2*deriv (fixedTargetLevel p q m X) 0=_ at out
  rw [out]
  have e0 : E 0=arcAt p q m := by dsimp only [E];rw [m0,mul_one,p0,q0];rfl
  rw [e0]
  have sep : b=cos p-cos q := rfl
  dsimp only [centralCoefficients,branchPolynomial,Γ,D,v,f,d]
  change _=_
  field_simp [hb,show b≠0 from hb,(sqrt_pos.mpr (arc_rad_pos (show |m|<1 by simpa [abs_of_pos hm.1] using hm.2) p)).ne',
    (sqrt_pos.mpr (arc_rad_pos (show |m|<1 by simpa [abs_of_pos hm.1] using hm.2) q)).ne']
  rw [sep]
  ring

theorem fixed_target_center {p q : ℝ} (hb : cos p-cos q≠0) (m X : ℝ) :
    fixedTargetLevel p q m X 0=(X-arcAt p q m)/normalizedLength m := by
  let b := cos p-cos q
  have r : (sin q^2-sin p^2+b^2)/(2*b)=cos p := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) hb)).2
    dsimp [b];linear_combination sin_sq_add_cos_sq q-sin_sq_add_cos_sq p
  have s : cos p-b=cos q := by dsimp [b];ring
  unfold fixedTargetLevel
  simp only [mul_zero,zero_div,cos_zero,sin_zero,mul_one,add_zero,sub_zero]
  change (X/(sin p^2+_)-_)/_=_
  dsimp only [b] at r s
  rw [r,s,sin_sq_add_cos_sq,div_one,mul_one,localPhase_center,localPhase_center]
  rfl

/-- At fixed endpoint phases the outer critical target and its scaled height
extend analytically through m=0. Near the outer limit, the stationary target
is unique among all targets for the reconstructed level. -/
theorem physical_outer_continuation {p q : ℝ} (sep : 0<cos p-cos q)
    (opp : cos p*cos q<0) (arc : 0<sin (q-p)) :
    let A₀ := outerScale p q
    ∃ A H : ℝ → ℝ, AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ H 0 ∧
      A 0=A₀ ∧ H 0=A₀/π ∧
      (fun m => A m-A₀) =O[𝓝 0] (fun m => m) ∧
      (fun m => H m-A₀/π) =O[𝓝 0] (fun m => m) ∧
      ∀ᶠ m in 𝓝 0, 0<m →
        A₀/2<A m ∧ m*fixedTargetLevel p q m (A m/m) 0=H m ∧
        ∀ x, A₀/2<x → (deriv (fixedTargetLevel p q m (x/m)) 0=0 ↔ x=A m) := by
  intro A₀
  let a := fun m => (centralCoefficients p q m).1
  let b := fun m => (centralCoefficients p q m).2.1
  let g := fun m => (centralCoefficients p q m).2.2
  let A := fun m => (-b m+sqrt (b m^2-4*m*g m*a m))/(2*g m)
  let H := fun m => (A m-m*arcAt p q m)/normalizedLength m
  obtain ⟨areg,av,critical⟩ := analytic_outer_target sep opp arc
  change AnalyticAt ℝ A 0 at areg
  change A 0=A₀ at av
  change ∀ᶠ m in 𝓝 0, m*a m+b m*A m+g m*(A m)^2=0 at critical
  have pos : 0<A₀ := div_pos_of_neg_of_neg (neg_lt_zero.mpr arc) opp
  have dom : |(0:ℝ)|<1 := by norm_num
  have jr := arcAt_analytic p q dom
  have lr := normalized_length_analytic dom
  have ln : normalizedLength 0≠0 := normalized_length_at_zero.symm ▸ pi_ne_zero
  have hr : AnalyticAt ℝ H 0 := by dsimp only [H];fun_prop (disch := assumption)
  have hv : H 0=A₀/π := by simp [H,av,normalized_length_at_zero]
  refine ⟨A,H,areg,hr,av,hv,?_,?_,?_⟩
  · simpa only [av,sub_zero] using areg.differentiableAt.isBigO_sub
  · simpa only [hv,sub_zero] using hr.differentiableAt.isBigO_sub
  have coefficients := central_coefficients_analytic p q dom
  have B : AnalyticAt ℝ b 0 := analyticAt_fst.comp (analyticAt_snd.comp coefficients)
  have G : AnalyticAt ℝ g 0 := analyticAt_snd.comp (analyticAt_snd.comp coefficients)
  obtain ⟨b0,g0⟩ := central_coefficients_limit p q
  change b 0=_ at b0
  change g 0=_ at g0
  have gp : 0<g 0 := g0 ▸ div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr pi_pos) opp) sep
  let other := fun m => -b m/g m-A m
  have oreg : ContinuousAt other 0 := ((B.continuousAt.neg.div G.continuousAt gp.ne').sub areg.continuousAt)
  have ov : other 0=0 := by
    dsimp only [other];rw [av,b0,g0]
    dsimp only [A₀,outerScale];field_simp [pi_ne_zero,sep.ne',opp.ne]
    ring
  have small := oreg.eventually (Iio_mem_nhds (show other 0<A₀/2 by rw [ov];linarith))
  have large := areg.continuousAt.eventually (Ioi_mem_nhds (show A₀/2<A 0 by rw [av];linarith))
  filter_upwards [critical,lr.continuousAt.eventually_ne ln,G.continuousAt.eventually_ne gp.ne',
    small,large,Iio_mem_nhds (show (0:ℝ)<1 by norm_num)] with m hroot hl hg hother hA hm
  intro hp
  refine ⟨hA,?_,?_⟩
  · rw [fixed_target_center sep.ne'];dsimp only [H];field_simp [hp.ne',hl]
  · intro x hx
    have d := fixed_target_polynomial (p:=p) (q:=q) ⟨hp,hm⟩ sep.ne' hl (x/m)
    change normalizedLength m^2*deriv (fixedTargetLevel p q m (x/m)) 0 =
      a m+b m*(x/m)+(m*g m)*(x/m)^2 at d
    have scaled : m*(normalizedLength m^2*deriv (fixedTargetLevel p q m (x/m)) 0)=m*a m+b m*x+g m*x^2 := by
      rw [d];field_simp [hp.ne']
    have product : m*a m+b m*x+g m*x^2=(x-A m)*(b m+g m*(x+A m)) := by linear_combination hroot
    rw [product] at scaled
    have distinct : b m+g m*(x+A m)≠0 := by
      intro h
      have eqn : x=other m := by dsimp [other];field_simp [hg];linarith only [h]
      linarith only [eqn,hx,show other m<A₀/2 from hother]
    constructor
    · intro h;rw [h,mul_zero,mul_zero] at scaled
      exact sub_eq_zero.mp ((mul_eq_zero.mp scaled.symm).resolve_right distinct)
    · rintro rfl;rw [sub_self,zero_mul] at scaled
      exact (mul_eq_zero.mp ((mul_eq_zero.mp scaled).resolve_left hp.ne')).resolve_left (pow_ne_zero _ hl)

/-- The constant coefficient at zero modulus recovers the inner critical
scale for all admissible phase pairs, including a zero endpoint cosine. -/
theorem inner_coefficient_center {μ η : ℝ} (hm : μ∈Ioo 0 π) (he : η∈Ioo 0 (π/2)) :
    let p := μ-η
    let q := μ+η
    let c := centralCoefficients p q 0
    c.1+c.2.1*criticalScale μ η=0 := by
  intro p q c
  have sm := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have se := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2,pi_pos])
  have ce := cos_pos_of_mem_Ioo (x:=η) ⟨by linarith [he.1,pi_pos],he.2⟩
  have sep : cos p-cos q=2*sin μ*sin η := by dsimp [p,q];rw [cos_add,cos_sub];ring
  dsimp only [c,centralCoefficients,endpointSpeed]
  simp only [zero_mul,sub_zero,sqrt_one,div_one,mul_one,zero_pow (by decide : 2≠0),
    add_zero,normalized_length_at_zero]
  rw [sep]
  dsimp only [p,q,criticalScale]
  rw [sin_sub,sin_add,cos_sub,cos_add,tan_eq_sin_div_cos,cos_two_mul]
  field_simp [sm.ne',se.ne',ce.ne']
  grind only [sin_sq_add_cos_sq μ,sin_sq_add_cos_sq η]

/-- At fixed phases, the small critical target has an analytic scaled root
through zero even when the quadratic coefficient vanishes. -/
theorem physical_inner_continuation {μ η : ℝ} (hm : μ∈Ioo 0 π) (he : η∈Ioo 0 (π/2)) :
    let p := μ-η
    let q := μ+η
    let X₀ := criticalScale μ η
    ∃ X : ℝ → ℝ, AnalyticAt ℝ X 0 ∧ X 0=X₀ ∧
      (fun m => X m-X₀) =O[𝓝 0] (fun m => m) ∧
      ∀ᶠ m in 𝓝 0, 0<m → 0<X m ∧ deriv (fixedTargetLevel p q m (X m)) 0=0 := by
  intro p q X₀
  let a := fun m => (centralCoefficients p q m).1
  let b := fun m => (centralCoefficients p q m).2.1
  let g := fun m => (centralCoefficients p q m).2.2
  let D := fun m => b m^2-4*m*g m*a m
  let den := fun m => -b m+sqrt (D m)
  let X := fun m => 2*a m/den m
  have sm := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have se := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2,pi_pos])
  have s2 := sin_pos_of_pos_of_lt_pi (show 0<2*η by linarith [he.1]) (by linarith [he.2] : 2*η<π)
  have diff : q-p=2*η := by dsimp [p,q];ring
  have sep : cos p-cos q=2*sin μ*sin η := by dsimp [p,q];rw [cos_add,cos_sub];ring
  have gap := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) sm) se
  have dom : |(0:ℝ)|<1 := by norm_num
  have H := central_coefficients_analytic p q dom
  have ar : AnalyticAt ℝ a 0 := analyticAt_fst.comp H
  have br : AnalyticAt ℝ b 0 := analyticAt_fst.comp (analyticAt_snd.comp H)
  have gr : AnalyticAt ℝ g 0 := analyticAt_snd.comp (analyticAt_snd.comp H)
  have b0 := (central_coefficients_limit p q).1
  change b 0=_ at b0
  have bn : b 0<0 := by rw [b0,diff,sep];exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) s2) gap
  have dr : AnalyticAt ℝ D 0 := by dsimp only [D];fun_prop
  have dv : D 0=b 0^2 := by simp [D]
  have pos := dv.symm ▸ sq_pos_of_ne_zero bn.ne
  have sr := analytic_sqrt_pos dr pos
  have dv0 : den 0= -2*b 0 := by dsimp only [den];rw [dv,sqrt_sq_eq_abs,abs_of_neg bn];ring
  have dp : 0<den 0 := by rw [dv0];linarith
  have reg : AnalyticAt ℝ den 0 := br.neg.add sr
  have xr : AnalyticAt ℝ X 0 := by dsimp only [X];fun_prop (disch := exact dp.ne')
  have eqn : a 0+b 0*X₀=0 := inner_coefficient_center hm he
  have xv : X 0=X₀ := by
    dsimp only [X];rw [dv0];field_simp [bn.ne];linarith only [eqn]
  have xp : 0<X 0 := xv.symm ▸ (limiting_critical_scale hm he).1
  have lr := normalized_length_analytic dom
  have ln : normalizedLength 0≠0 := normalized_length_at_zero.symm ▸ pi_ne_zero
  refine ⟨X,xr,xv,?_,?_⟩
  · simpa only [xv,sub_zero] using xr.differentiableAt.isBigO_sub
  filter_upwards [xr.continuousAt.eventually (Ioi_mem_nhds xp),
    reg.continuousAt.eventually_ne dp.ne',dr.continuousAt.eventually (Ioi_mem_nhds pos),
    lr.continuousAt.eventually_ne ln,Iio_mem_nhds (show (0:ℝ)<1 by norm_num)] with m hX hd hD hl hm1
  intro hp
  refine ⟨hX,?_⟩
  have d := fixed_target_polynomial (p:=p) (q:=q) ⟨hp,hm1⟩ (sep.symm ▸ gap.ne') hl (X m)
  change normalizedLength m^2*deriv (fixedTargetLevel p q m (X m)) 0=
    a m+b m*X m+(m*g m)*(X m)^2 at d
  have eqn : a m+b m*X m+(m*g m)*(X m)^2=0 := by
    dsimp only [X]
    field_simp [hd]
    dsimp only [den]
    have ss := sq_sqrt (le_of_lt (show 0<D m from hD))
    generalize sqrt (D m)=s at ss ⊢
    dsimp only [D] at ss
    linear_combination a m*ss
  rw [eqn] at d
  exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero _ hl)

/-- For fixed admissible phases, the physical inner branch is locally unique
and its height differs from (tan η−η)/π by O(m). -/
theorem physical_inner_height {μ η : ℝ} (hm : μ∈Ioo 0 π) (he : η∈Ioo 0 (π/2)) :
    let p := μ-η
    let q := μ+η
    let X₀ := criticalScale μ η
    ∃ X H : ℝ → ℝ, AnalyticAt ℝ X 0 ∧ X 0=X₀ ∧ AnalyticAt ℝ H 0 ∧ H 0=(tan η-η)/π ∧
      (fun m => X m-X₀) =O[𝓝 0] (fun m => m) ∧
      (fun m => H m-(tan η-η)/π) =O[𝓝 0] (fun m => m) ∧
      ∀ᶠ m in 𝓝 0, 0<m →
        0<X m ∧ |X m-X₀|<1 ∧ fixedTargetLevel p q m (X m) 0=H m ∧
        ∀ x, |x-X₀|<1 → (deriv (fixedTargetLevel p q m x) 0=0 ↔ x=X m) := by
  intro p q X₀
  obtain ⟨X,xr,xv,rate,root⟩ := physical_inner_continuation hm he
  let H := fun m => (X m-arcAt p q m)/normalizedLength m
  have sm := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have se := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2,pi_pos])
  have ce := cos_pos_of_mem_Ioo (x:=η) ⟨by linarith [he.1,pi_pos],he.2⟩
  have gap : 0<cos p-cos q := by
    dsimp [p,q];rw [cos_add,cos_sub];linarith [mul_pos sm se]
  have dom : |(0:ℝ)|<1 := by norm_num
  have jr := arcAt_analytic p q dom
  have lr := normalized_length_analytic dom
  have ln : normalizedLength 0≠0 := normalized_length_at_zero.symm ▸ pi_ne_zero
  have hr : AnalyticAt ℝ H 0 := (xr.sub jr).div lr ln
  have area : arcAt p q 0=η-cos (2*μ)*sin η*cos η := by
    simp only [arcAt,normalizedArc,zero_mul,sub_zero,sqrt_one,div_one,p,q]
    rw [integral_sin_sq,sin_add,cos_add,sin_sub,cos_sub,cos_two_mul]
    linear_combination sin η*cos η*(sin_sq_add_cos_sq μ)
  have hv : H 0=(tan η-η)/π := by
    dsimp only [H];rw [xv,area,normalized_length_at_zero]
    unfold criticalScale;rw [tan_eq_sin_div_cos];field_simp [ce.ne',pi_ne_zero];ring
  refine ⟨X,H,xr,xv,hr,hv,rate,?_,?_⟩
  · simpa only [hv,sub_zero] using hr.differentiableAt.isBigO_sub
  let b := fun m => (centralCoefficients p q m).2.1
  let g := fun m => (centralCoefficients p q m).2.2
  have coeff := central_coefficients_analytic p q dom
  have br : AnalyticAt ℝ b 0 := analyticAt_fst.comp (analyticAt_snd.comp coeff)
  have gr : AnalyticAt ℝ g 0 := analyticAt_snd.comp (analyticAt_snd.comp coeff)
  have bneg : b 0<0 := by
    change (centralCoefficients p q 0).2.1<0
    rw [(central_coefficients_limit p q).1,show q-p=2*η by dsimp [p,q];ring]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos)
      (sin_pos_of_pos_of_lt_pi (by linarith [he.1]) (by linarith [he.2]))) gap
  let upper := fun m : ℝ => b m+|m*g m| *(1+|X₀|+|X m|)
  have ub : ContinuousAt upper 0 := by
    have := br.continuousAt;have := gr.continuousAt;have := xr.continuousAt;dsimp [upper];fun_prop
  have u0 : upper 0<0 := by simpa [upper] using bneg
  have xnear : ContinuousAt (fun m => |X m-X₀|) 0 := (xr.continuousAt.sub continuousAt_const).abs
  filter_upwards [root,ub.eventually (Iio_mem_nhds u0),lr.continuousAt.eventually_ne ln,
    xnear.eventually (Iio_mem_nhds (show |X 0-X₀|<1 by rw [show X 0=X₀ from xv,sub_self,abs_zero];norm_num)),Iio_mem_nhds (show (0:ℝ)<1 by norm_num)]
    with m crt hu hl hx0 hm1
  intro hp
  obtain ⟨positive,hroot⟩ := crt hp
  refine ⟨positive,hx0,fixed_target_center gap.ne' _ _,fun x hx => ⟨fun hxroot => ?_,fun h => h ▸ hroot⟩⟩
  have poly (y : ℝ) (hy : deriv (fixedTargetLevel p q m y) 0=0) :
      (centralCoefficients p q m).1+b m*y+m*g m*y^2=0 := by
    have eqn := fixed_target_polynomial (p:=p) (q:=q) ⟨hp,hm1⟩ gap.ne' hl y
    rw [hy,mul_zero] at eqn;exact eqn.symm
  have fact : (x-X m)*(b m+m*g m*(x+X m))=0 := by linear_combination poly x hxroot-poly (X m) hroot
  have bound : |x|≤1+|X₀| := by
    calc |x| = |(x-X₀)+X₀| := by rw [sub_add_cancel]
         _ ≤ |x-X₀|+|X₀| := abs_add_le _ _
         _ ≤ _ := by linarith
  have lim : m*g m*(x+X m)≤|m*g m| *(1+|X₀|+|X m|) := by
    calc _ ≤ |m*g m*(x+X m)| := le_abs_self _
         _ = _ := abs_mul _ _
         _ ≤ _ := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_left bound _)) (abs_nonneg _)
  have strict : b m+m*g m*(x+X m)<0 := by linarith only [lim,show upper m<0 from hu]
  exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right strict.ne)

end JacobiConcrete.FirstCaustic
