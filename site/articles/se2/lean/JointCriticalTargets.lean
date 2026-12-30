import SE2Conjugate.NormalizedElliptic

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set
open scoped Topology

private abbrev Parameters := ℝ × ℝ × ℝ

/-- Differentiate the normalized arc in the modulus direction while retaining
both endpoint angles as independent parameters. -/
theorem joint_arc_modulus_rate {w : Parameters} (hm : |w.1| < 1) :
    AnalyticAt ℝ (fun x : Parameters => deriv (arcAt x.2.1 x.2.2) x.1) w := by
  let J := fun x : Parameters => normalizedArc x.1 x.2.1 x.2.2
  let e : Parameters := (1,0,0)
  have H : AnalyticAt ℝ J w := normalized_arc_analytic hm
  have E := (ContinuousLinearMap.apply ℝ ℝ e).analyticAt (fderiv ℝ J w)
  apply (E.comp H.fderiv).congr
  filter_upwards [continuousAt_fst.abs (Iio_mem_nhds hm)] with x hx
  have d : HasDerivAt (fun m : ℝ => (m,x.2)) e x.1 :=
    (hasDerivAt_id' x.1).prodMk (hasDerivAt_const _ _)
  exact ((normalized_arc_analytic hx).differentiableAt.hasFDerivAt.comp_hasDerivAt x.1 d).deriv.symm

private theorem analytic_sqrt {f : Parameters → ℝ} {w : Parameters}
    (h : AnalyticAt ℝ f w) (hp : 0 < f w) : AnalyticAt ℝ (fun x => sqrt (f x)) w := by
  have a : AnalyticAt ℝ (fun x => exp (log (f x)/2)) w := by fun_prop (disch := assumption)
  apply a.congr
  filter_upwards [h.continuousAt.eventually (Ioi_mem_nhds hp)] with x hx
  have sq : exp (log (f x)/2)^2=f x := by
    rw [←Real.exp_nat_mul];convert Real.exp_log (show 0<f x from hx) using 2;push_cast;ring
  exact (Real.sqrt_sq (Real.exp_pos _).le).symm.trans (congrArg sqrt sq)

theorem joint_critical_coefficients {w : Parameters} (hm : |w.1| < 1)
    (sep : cos w.2.1 - cos w.2.2 ≠ 0) :
    AnalyticAt ℝ (fun x : Parameters => centralCoefficients x.2.1 x.2.2 x.1) w := by
  have mr : AnalyticAt ℝ (fun x : Parameters => x.1) w := analyticAt_fst
  have pr : AnalyticAt ℝ (fun x : Parameters => x.2.1) w := analyticAt_fst.comp analyticAt_snd
  have qr : AnalyticAt ℝ (fun x : Parameters => x.2.2) w := analyticAt_snd.comp analyticAt_snd
  have pos (t : ℝ) : 0 < 1-w.1*sin t^2 := by
    have H := mul_le_mul_of_nonneg_right (le_abs_self w.1) (sq_nonneg (sin t))
    have U := mul_le_mul_of_nonneg_left (sin_sq_le_one t) (abs_nonneg w.1)
    linarith
  have speed {f : Parameters → ℝ} (h : AnalyticAt ℝ f w) :
      AnalyticAt ℝ (fun x => endpointSpeed (f x) x.1) w :=
    analytic_sqrt (by fun_prop) (pos _)
  have hp := speed (f:=fun x => x.2.1) (analyticAt_fst.comp analyticAt_snd)
  have hq := speed (f:=fun x => x.2.2) (analyticAt_snd.comp analyticAt_snd)
  have nz (t : ℝ) : endpointSpeed t w.1 ≠ 0 := (sqrt_pos.mpr (pos t)).ne'
  have sep' : 2*(cos w.2.1-cos w.2.2)≠0 := mul_ne_zero (by norm_num) sep
  have hj : AnalyticAt ℝ (fun x : Parameters => arcAt x.2.1 x.2.2 x.1) w := normalized_arc_analytic hm
  have hd := joint_arc_modulus_rate hm
  have hl := normalized_length_analytic hm
  have hL : AnalyticAt ℝ (fun x : Parameters => normalizedLength x.1) w := hl.comp analyticAt_fst
  have hD : AnalyticAt ℝ (fun x : Parameters => deriv normalizedLength x.1) w := hl.deriv.comp analyticAt_fst
  unfold centralCoefficients
  apply AnalyticAt.prod _ (AnalyticAt.prod _ _) <;> fun_prop (disch := first | assumption | apply nz)

/-- The rationalized root is regular even when the quadratic coefficient
vanishes. The other root is expressed in the unscaled target coordinate. -/
theorem joint_critical_targets {p q : ℝ} (sep : 0 < cos p-cos q) (arc : 0 < sin (q-p)) :
    let w : Parameters := (0,p,q)
    let coeff := fun x : Parameters => centralCoefficients x.2.1 x.2.2 x.1
    let a := fun x => (coeff x).1
    let b := fun x => (coeff x).2.1
    let g := fun x => (coeff x).2.2
    let den := fun x => -b x + sqrt (b x^2-4*x.1*g x*a x)
    AnalyticAt ℝ (fun x => 2*a x/den x) w ∧
      (cos p*cos q<0 → AnalyticAt ℝ (fun x => den x/(2*g x)) w) := by
  intro w coeff a b g den
  have H : AnalyticAt ℝ coeff w := joint_critical_coefficients (by norm_num [w]) sep.ne'
  have ar : AnalyticAt ℝ a w := analyticAt_fst.comp H
  have br : AnalyticAt ℝ b w := analyticAt_fst.comp (analyticAt_snd.comp H)
  have gr : AnalyticAt ℝ g w := analyticAt_snd.comp (analyticAt_snd.comp H)
  have ⟨B,G⟩ := central_coefficients_limit p q
  change b w=_ at B
  change g w=_ at G
  have bn : b w<0 := B ▸ div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) arc) sep
  have mr : AnalyticAt ℝ (fun x : Parameters => x.1) w := analyticAt_fst
  let D := fun x : Parameters => b x^2-4*x.1*g x*a x
  have dr : AnalyticAt ℝ D w := by dsimp only [D];fun_prop
  have dv : D w=b w^2 := by simp [D,w]
  have sr := analytic_sqrt dr (dv.symm ▸ sq_pos_of_ne_zero bn.ne)
  have hr : AnalyticAt ℝ den w := br.neg.add sr
  have dn : den w≠0 := by
    change -b w + sqrt (D w) ≠ 0
    rw [dv,sqrt_sq_eq_abs,abs_of_neg bn];linarith
  refine ⟨(analyticAt_const.mul ar).div hr dn,?_⟩
  intro opp
  have gp : 0<g w := G ▸ div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr pi_pos) opp) sep
  exact hr.div (analyticAt_const.mul gr) (mul_ne_zero (by norm_num) gp.ne')

private theorem outer_stationary_identity {a b g m t : ℝ} (hg : g≠0) (hm : m≠0)
    (ht : t^2=b^2-4*m*g*a) :
    let X := (-b+t)/(2*g)/m
    a+b*X+m*g*X^2=0 := by
  dsimp only
  field_simp [hg,hm]
  linear_combination ht

def targetStationarity (x : ℝ × ℝ × ℝ) : Prop :=
  let c := centralCoefficients x.2.1 x.2.2 x.1
  let a := c.1
  let b := c.2.1
  let g := c.2.2
  let s := -b+sqrt (b^2-4*x.1*g*a)
  let slope := fun X => deriv (fixedTargetLevel x.2.1 x.2.2 x.1 X) 0
  slope (2*a/s)=0 ∧ (g≠0 → slope (s/(2*g)/x.1)=0)

set_option maxHeartbeats 800000 in
/-- Both explicit targets solve the physical stationarity equation throughout
a neighborhood in all three parameters. The outer target uses A/m in the
scaled chart and requires a nonzero quadratic coefficient. -/
theorem joint_target_stationarity {p q : ℝ} (sep : 0 < cos p-cos q) (arc : 0 < sin (q-p)) :
    ∀ᶠ x : Parameters in 𝓝 (0,p,q), 0<x.1 →
      targetStationarity x := by
  let w : Parameters := (0,p,q)
  let c := fun x : Parameters => centralCoefficients x.2.1 x.2.2 x.1
  let a := fun x => (c x).1
  let b := fun x => (c x).2.1
  let g := fun x => (c x).2.2
  let D := fun x : Parameters => b x^2-4*x.1*g x*a x
  have H : ContinuousAt c w := (joint_critical_coefficients (by norm_num [w]) sep.ne').continuousAt
  have ca : ContinuousAt a w := continuousAt_fst.comp H
  have cb : ContinuousAt b w := continuousAt_fst.comp (continuousAt_snd.comp H)
  have cg : ContinuousAt g w := continuousAt_snd.comp (continuousAt_snd.comp H)
  have cd : ContinuousAt D w := by dsimp only [D];fun_prop
  have B := (central_coefficients_limit p q).1
  change b w=_ at B
  have bn : b w<0 := B ▸ div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) arc) sep
  have dv : D w=b w^2 := by simp [D,w]
  have dp := dv.symm ▸ sq_pos_of_ne_zero bn.ne
  have gap : ContinuousAt (fun x : Parameters => cos x.2.1-cos x.2.2) w := by fun_prop
  have L : ContinuousAt (fun x : Parameters => normalizedLength x.1) w :=
    (normalized_length_analytic (m:=w.1) (by norm_num [w])).continuousAt.comp (continuousAt_fst (p:=w))
  filter_upwards [cd.eventually (Ioi_mem_nhds dp), cb.eventually (Iio_mem_nhds bn),
    gap.eventually_ne sep.ne', L.eventually_ne (normalized_length_at_zero.symm ▸ pi_ne_zero),
    (continuousAt_fst (p:=w)).eventually (Iio_mem_nhds (show w.1<1 by norm_num [w]))] with x hd hb hg hl hm
  intro hp
  let s := -b x+sqrt (D x)
  have sn : s≠0 := (add_pos_of_pos_of_nonneg (neg_pos.mpr hb) (sqrt_nonneg _)).ne'
  have ss := sq_sqrt (le_of_lt (show 0<D x from hd))
  have solve (X : ℝ) (root : a x+b x*X+x.1*g x*X^2=0) :
      deriv (fixedTargetLevel x.2.1 x.2.2 x.1 X) 0=0 := by
    have d := fixed_target_polynomial (p:=x.2.1) (q:=x.2.2) ⟨hp,hm⟩ hg hl X
    change normalizedLength x.1^2 * deriv (fixedTargetLevel x.2.1 x.2.2 x.1 X) 0 =
      a x+b x*X+x.1*g x*X^2 at d
    rw [root] at d
    exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero _ hl)
  constructor
  · apply solve (2*a x/s)
    field_simp [sn]
    dsimp only [s];generalize sqrt (D x)=t at ss ⊢
    dsimp only [D] at ss
    linear_combination a x*ss
  · intro hn
    apply solve (s/(2*g x)/x.1)
    exact outer_stationary_identity hn hp.ne' ss

/-- A single positive-modulus neighborhood works for stationarity at every
endpoint pair in a compact subset of the admissible region. -/
theorem compact_target_stationarity {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (admissible : ∀ y∈P, 0<cos y.1-cos y.2 ∧ 0<sin (y.2-y.1)) :
    ∀ᶠ m : ℝ in 𝓝 0, 0<m → ∀ y∈P, targetStationarity (m,y) := by
  let S : Set Parameters := {x | 0<x.1 → targetStationarity x}
  have near (y) (hy : y∈P) : S ∈ (𝓝 (0:ℝ)) ×ˢ (𝓝 y) := by
    rw [←nhds_prod_eq]
    exact joint_target_stationarity (admissible y hy).1 (admissible y hy).2
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp (hc.mem_prod_nhdsSet_of_forall near)
  filter_upwards [hU] with m hm
  intro pos y hy
  exact hUV ⟨hm, subset_of_mem_nhdsSet hV hy⟩ pos

end JacobiConcrete.FirstCaustic
