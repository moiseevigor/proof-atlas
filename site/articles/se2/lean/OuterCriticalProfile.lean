import SE2Conjugate.FiniteBranchPolynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set

/-- Zero-modulus squared radius reconstructed from translated endpoint heights
and their prescribed horizontal separation. -/
def outerMass (p q A w : ℝ) :=
  let B := cos p-cos q-A*w/2
  let R := ((sin q+w/2)^2-(sin p+w/2)^2+B^2)/(2*B)
  (sin p+w/2)^2+R^2

def outerLevel (p q A w : ℝ) := A/(π*outerMass p q A w)

def outerScale (p q : ℝ) := -sin (q-p)/(cos p*cos q)

/-- The horizontal velocities cancel in the central radial derivative.
The resulting numerator is affine in the target coordinate. -/
theorem outer_mass_rate {p q : ℝ} (hb : cos p-cos q≠0) (A : ℝ) :
    outerMass p q A 0=1 ∧ HasDerivAt (outerMass p q A)
      ((sin (q-p)+cos p*cos q*A)/(cos p-cos q)) 0 := by
  let b := cos p-cos q
  have height (t : ℝ) : HasDerivAt (fun w : ℝ => sin t+w/2) (1/2) 0 :=
    ((hasDerivAt_id' 0).div_const 2).const_add _
  have gap : HasDerivAt (fun w : ℝ => b-A*w/2) (-1*A/2) 0 := by
    apply ((((hasDerivAt_id' 0).const_mul A).div_const 2).const_sub b).congr_deriv
    ring
  obtain ⟨val,_,rate⟩ := finite_mass_rate (sin_sq_add_cos_sq p) (sin_sq_add_cos_sq q)
    (b:=b) rfl hb (by simp : sin p+(0:ℝ)/2=sin p) (by simp : sin q+(0:ℝ)/2=sin q)
    (by simp : b-A*0/2=b) (height p) (height q) gap
  constructor
  · unfold outerMass
    dsimp at val
    simpa [val,b] using (show (sin p+0/2)^2+(((sin q+0/2)^2-(sin p+0/2)^2+(b-A*0/2)^2)/(2*(b-A*0/2)))^2=1 by
      rw [show ((sin q+0/2)^2-(sin p+0/2)^2+(b-A*0/2)^2)/(2*(b-A*0/2))=cos p from val];simp)
  · apply rate.congr_deriv
    dsimp [b];rw [sin_sub];field_simp [hb];ring

/-- Both zeros of the central slope, including the trivial A=0 solution. -/
theorem outer_level_roots {p q : ℝ} (hb : cos p-cos q≠0) (hc : cos p*cos q≠0) (A : ℝ) :
    deriv (outerLevel p q A) 0 =
      -A*((sin (q-p)+cos p*cos q*A)/(cos p-cos q))/π ∧
    (deriv (outerLevel p q A) 0=0 ↔ A=0 ∨ A=outerScale p q) := by
  obtain ⟨base,dm⟩ := outer_mass_rate hb A
  have eqn : deriv (outerLevel p q A) 0 = _ := ((hasDerivAt_const (0:ℝ) A).div (dm.const_mul π)
    (by simp [base])).deriv
  have rate : deriv (outerLevel p q A) 0 = -A*((sin (q-p)+cos p*cos q*A)/(cos p-cos q))/π := by
    rw [eqn,base];field_simp [pi_ne_zero,hb];ring
  refine ⟨rate,?_⟩
  rw [rate]
  simp only [div_eq_zero_iff,or_iff_left pi_ne_zero,mul_eq_zero,neg_eq_zero,or_iff_left hb]
  apply or_congr_right
  rw [outerScale,eq_div_iff hc]
  constructor <;> intro H <;> linarith only [H]

/-- At the nonzero root the two radii supply positive weights that cancel
the common horizontal motion. The remaining displacement is a sum of squares. -/
theorem outer_radius_balance {p q w r : ℝ} (hb : cos p-cos q≠0) (hc : cos p*cos q≠0)
    (circle : (sin p+w/2)^2+r^2 =
      (sin q+w/2)^2+(r-(cos p-cos q-outerScale p q*w/2))^2) :
    let b := cos p-cos q
    (sin p+w/2)^2+r^2 = 1+w^2/4+
      (-cos q/b)*(r-cos p)^2+(cos p/b)*(r-cos p+outerScale p q*w/2)^2 := by
  intro b
  have stat : cos p*cos q*outerScale p q= -(sin q*cos p-cos q*sin p) := by
    unfold outerScale;rw [sin_sub,mul_comm (cos p*cos q),div_mul_cancel₀ _ hc]
  dsimp only [b]
  field_simp [hb]
  linear_combination 16*(cos p*circle - cos q*sin_sq_add_cos_sq p + cos p*sin_sq_add_cos_sq q + w*stat)

/-- Finite displacements anywhere on the nonsingular reconstruction chart
lower the level strictly from its central value. -/
theorem outer_peak_bound {p q w : ℝ} (hp : 0<cos p) (hq : cos q<0)
    (hs : 0<sin (q-p)) (chart : cos p-cos q-outerScale p q*w/2≠0) :
    1+w^2/4 ≤ outerMass p q (outerScale p q) w ∧
    (w≠0 → outerLevel p q (outerScale p q) w < outerScale p q/π) := by
  let A := outerScale p q
  let b := cos p-cos q
  let B := b-A*w/2
  let r := ((sin q+w/2)^2-(sin p+w/2)^2+B^2)/(2*B)
  have bp : 0<b := sub_pos.mpr (hq.trans hp)
  have cp := mul_neg_of_pos_of_neg hp hq
  have ap : 0<A := div_pos_of_neg_of_neg (neg_lt_zero.mpr hs) cp
  have circle : (sin p+w/2)^2+r^2=(sin q+w/2)^2+(r-B)^2 := by
    dsimp [r];field_simp [show B≠0 from chart];ring
  have H := outer_radius_balance bp.ne' cp.ne circle
  have l : 0≤ -cos q/b := div_nonneg (by linarith) bp.le
  have u : 0≤cos p/b := div_nonneg hp.le bp.le
  have bound : 1+w^2/4≤outerMass p q A w := by
    change 1+w^2/4≤(sin p+w/2)^2+r^2
    rw [H]
    exact (le_add_of_nonneg_right (mul_nonneg l (sq_nonneg _))).trans (le_add_of_nonneg_right (mul_nonneg u (sq_nonneg _)))
  refine ⟨bound,fun hw => ?_⟩
  have bigger : 1<outerMass p q A w := by linarith [sq_pos_of_ne_zero hw]
  unfold outerLevel
  apply div_lt_div_of_pos_left ap pi_pos
  exact lt_mul_of_one_lt_right pi_pos bigger


/-- The nonzero critical point is transverse as the unscaled target varies. -/
theorem outer_root_transverse {p q : ℝ} (hb : cos p-cos q≠0) (hc : cos p*cos q≠0) :
    HasDerivAt (fun A => deriv (outerLevel p q A) 0)
      (sin (q-p)/(π*(cos p-cos q))) (outerScale p q) := by
  let A := outerScale p q
  have eqn : (fun x => deriv (outerLevel p q x) 0)=
      (fun x => -x*((sin (q-p)+cos p*cos q*x)/(cos p-cos q))/π) :=
    funext fun x => (outer_level_roots hb hc x).1
  rw [eqn]
  have d := hasDerivAt_id' A
  apply ((d.neg.mul (((d.const_mul (cos p*cos q)).const_add _).div_const _)).div_const π).congr_deriv
  dsimp only [Pi.neg_apply,A,outerScale]
  field_simp [hc,hb,pi_ne_zero,mul_ne_zero_iff.mp hc |>.1,mul_ne_zero_iff.mp hc |>.2]
  ring

private theorem quadratic_jet {f g : ℝ → ℝ} {a : ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (eqn : f =ᶠ[nhds 0] fun w => a+w^2*g w) : iteratedDeriv 2 f 0=2*g 0 := by
  rw [eqn.iteratedDeriv_eq 2, iteratedDeriv_const_add (by decide : 0<2)]
  have h := iteratedDeriv_fun_mul (show ContDiffAt ℝ 2 (fun w : ℝ => w^2) 0 by fun_prop) hg
  rw [h]
  norm_num [Finset.sum_range_succ,iteratedDeriv_fun_pow_zero]

/-- At the outer root the exact central curvature of the physical limiting
level only involves the two endpoint cosines. -/
theorem outer_level_curvature {p q : ℝ} (hp : 0<cos p) (hq : cos q<0) :
    let A := outerScale p q
    outerLevel p q A 0=A/π ∧ iteratedDeriv 2 (outerLevel p q A) 0=
      -A/π*((cos p^2+cos p*cos q+cos q^2)/(2*cos p^2*cos q^2)) := by
  intro A
  let b := cos p-cos q
  let B := fun w : ℝ => b-A*w/2
  let V := fun w : ℝ => (sin q-sin p+A*cos q+A^2*w/4)/(2*B w)
  let H := fun w : ℝ => 1/4+(-cos q/b)*(V w)^2+(cos p/b)*(V w+A/2)^2
  let M := outerMass p q A
  have bp : 0<b := sub_pos.mpr (hq.trans hp)
  have hc := mul_ne_zero hp.ne' hq.ne
  have at0 : B 0=b := by simp [B]
  have m0 : M 0=1 := (outer_mass_rate bp.ne' A).1
  have b0 : B 0≠0 := at0.symm ▸ bp.ne'
  have nearB : ∀ᶠ w in nhds 0, B w≠0 := (show ContinuousAt B 0 by dsimp [B];fun_prop).eventually_ne b0
  have stat : A*(cos p*cos q)= -(sin q*cos p-cos q*sin p) := by simp [A,outerScale,sin_sub,hc]
  have expansion : M =ᶠ[nhds 0] fun w => 1+w^2*H w := by
    filter_upwards [nearB] with w hw
    let r := ((sin q+w/2)^2-(sin p+w/2)^2+(B w)^2)/(2*B w)
    have circle : (sin p+w/2)^2+r^2=(sin q+w/2)^2+(r-B w)^2 := by dsimp [r];field_simp [hw];ring
    have step : r-cos p=w*V w := by
      dsimp only [r,V]
      field_simp [hw]
      dsimp only [B,b]
      linear_combination 16*(sin_sq_add_cos_sq q-sin_sq_add_cos_sq p)
    have h := outer_radius_balance bp.ne' hc circle
    change (sin p+w/2)^2+r^2=_
    rw [h, step]
    dsimp [H,b,A];ring
  have hreg : ContDiffAt ℝ 2 H 0 := by
    dsimp [H,V]
    fun_prop (disch := positivity)
  have mreg : ContDiffAt ℝ 2 M 0 := by
    apply ContDiffAt.congr_of_eventuallyEq _ expansion
    fun_prop
  let G := fun w => -A*H w/(π*M w)
  have greg : ContDiffAt ℝ 2 G 0 := by
    dsimp [G];fun_prop (disch := simp [m0,pi_ne_zero])
  have profile : outerLevel p q A =ᶠ[nhds 0] fun w => A/π+w^2*G w := by
    filter_upwards [expansion,mreg.continuousAt.eventually_ne (show M 0≠0 by rw [m0];norm_num)] with w he hn
    change A/(π*M w)=_
    dsimp only [G];field_simp [pi_ne_zero,hn];linear_combination -A*he
  have v0 : V 0= -sin p/(2*cos p) := by
    dsimp only [V];rw [at0];simp only [mul_zero,zero_div,add_zero]
    field_simp [hp.ne',bp.ne'];dsimp only [b];linear_combination stat
  have v1 : V 0+A/2= -sin q/(2*cos q) := by
    rw [v0];field_simp [hp.ne',hq.ne];linear_combination stat
  constructor
  · change A/(π*M 0)=_;rw [m0,mul_one]
  · rw [quadratic_jet greg profile]
    dsimp only [G,H]
    rw [m0,v1,v0,mul_one]
    simp only [div_pow,neg_sq]
    rw [sin_sq p,sin_sq q]
    field_simp [pi_ne_zero,hp.ne',hq.ne,bp.ne']
    dsimp only [b];ring

/-- At the manuscript angles and under its opposite-cosine condition the
nonzero limiting target is positive. Its peak height and negative curvature
are the three leading coefficients of the outer-branch expansion. -/
theorem outer_manuscript_peak {μ η : ℝ} (hm : μ∈Ioo 0 π) (he : η∈Ioo 0 (π/2))
    (opposite : cos (μ-η)*cos (μ+η)<0) :
    let p := μ-η
    let q := μ+η
    let A := -sin (2*η)/(cos p*cos q)
    let D := (3*cos μ^2*cos η^2+sin μ^2*sin η^2)/(2*cos p^2*cos q^2)
    0<A ∧ 0<D ∧ (∀ X, deriv (outerLevel p q X) 0=0 ↔ X=0 ∨ X=A) ∧
    HasDerivAt (fun X => deriv (outerLevel p q X) 0) (cos η/(π*sin μ)) A ∧
    outerLevel p q A 0=A/π ∧ iteratedDeriv 2 (outerLevel p q A) 0= -A*D/π ∧
    ∀ w, cos p-cos q-A*w/2≠0 → w≠0 → outerLevel p q A w < A/π := by
  intro p q A D
  have sm := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have se := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2,pi_pos])
  have s2 := sin_pos_of_pos_of_lt_pi (show 0<2*η by linarith [he.1]) (by linarith [he.2] : 2*η<π)
  have diff : q-p=2*η := by dsimp [p,q];ring
  have gap : cos p-cos q=2*sin μ*sin η := by dsimp [p,q];rw [cos_add,cos_sub];ring
  have g : 0<cos p-cos q := gap ▸ mul_pos (mul_pos (by norm_num) sm) se
  have op : cos p*cos q<0 := opposite
  have hp : 0<cos p := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h (by linarith))) op
  have hq : cos q<0 := by
    by_contra! h; exact (not_lt_of_ge (mul_nonneg hp.le h)) op
  have scale : outerScale p q=A := by simp [outerScale,A,diff]
  have pos : 0<A := div_pos_of_neg_of_neg (neg_lt_zero.mpr s2) op
  have dp : 0<D := by
    have cp2 := sq_pos_of_ne_zero hp.ne'
    have cq2 := sq_pos_of_ne_zero hq.ne
    dsimp only [D];positivity
  have trans := outer_root_transverse g.ne' op.ne
  rw [scale,diff,gap,sin_two_mul] at trans
  have curv := outer_level_curvature hp hq
  dsimp only at curv
  rw [scale] at curv
  refine ⟨pos,dp,fun X => by simpa [scale] using (outer_level_roots g.ne' op.ne X).2,
    trans.congr_deriv ?_,curv.1,?_,?_⟩
  · field_simp [sm.ne',se.ne',pi_ne_zero]
  · rw [curv.2]
    have num : cos p^2+cos p*cos q+cos q^2=3*cos μ^2*cos η^2+sin μ^2*sin η^2 := by
      dsimp [p,q];rw [cos_sub,cos_add];ring
    rw [num];dsimp only [D];ring
  · intro w hw hn
    rw [←scale] at hw ⊢
    exact (outer_peak_bound hp hq (diff.symm ▸ s2) hw).2 hn

/-- For positive modulus the stable outer formula never divides by m.
Factoring the quadratic identifies every real root and orders the two
physical target coordinates on either side of m. -/
theorem two_scaled_targets {a b g m : ℝ} (hm : 0<m) (hg : 0<g) (ha : 0<a)
    (edge : branchPolynomial a b (m*g) 1<0) :
    let r := interiorBranchRoot a b (m*g)
    let A := (-b+sqrt (b^2-4*a*(m*g)))/(2*g)
    0<m*r ∧ m*r<m ∧ m<A ∧
    ∀ x, branchPolynomial a b (m*g) x=0 ↔ m*x=m*r ∨ m*x=A := by
  intro r A
  obtain ⟨disc,hr,root⟩ := finite_branch_root ha edge
  let s := sqrt (b^2-4*a*(m*g))
  have ss : s^2=b^2-4*a*(m*g) := sq_sqrt disc.le
  have neg : a+b+m*g<0 := by simpa [branchPolynomial] using edge
  have gap : (b+2*a)^2<s^2 := by rw [ss];nlinarith [mul_neg_of_pos_of_neg ha neg]
  have se : 0≤s := sqrt_nonneg _
  have den : 0< -b+s := by nlinarith only [gap,ha,se,sq_nonneg (s+(b+2*a))]
  have prod : r*A=a/g := by
    change 2*a/(-b+s)*((-b+s)/(2*g))=_
    field_simp [den.ne',hg.ne']
  have sum : m*g*r+g*A= -b := by
    change m*g*(2*a/(-b+s))+g*((-b+s)/(2*g))=_
    field_simp [den.ne',hg.ne']
    linear_combination ss
  have fact (x : ℝ) : branchPolynomial a b (m*g) x=g*(x-r)*(m*x-A) := by
    unfold branchPolynomial
    have product := (eq_div_iff hg.ne').mp prod
    linear_combination x*sum-product
  have outer : m<A := by
    rw [fact, mul_one] at edge
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (mul_nonneg hg.le (sub_nonneg.mpr hr.2.le)) (sub_nonneg.mpr h))) edge
  refine ⟨mul_pos hm hr.1,by simpa using mul_lt_mul_of_pos_left hr.2 hm,outer,fun x => ?_⟩
  rw [fact]
  simp [mul_eq_zero,hg.ne',sub_eq_zero,hm.ne']


/-- If the finite coefficients extend analytically through zero modulus, so
does the outer root in the physical target coordinate. The proof uses the
quadratic formula, with a nonvanishing discriminant and denominator at zero. -/
theorem outer_root_analytic {a b g : ℝ → ℝ}
    (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0) (hg : AnalyticAt ℝ g 0)
    (slope : b 0<0) (lead : 0<g 0) :
    let D := fun m => b m^2-4*m*g m*a m
    let A := fun m => (-b m+sqrt (D m))/(2*g m)
    AnalyticAt ℝ A 0 ∧ A 0= -b 0/g 0 ∧
      ∀ᶠ m in nhds 0, m*a m+b m*A m+g m*(A m)^2=0 := by
  intro D A
  have hd : AnalyticAt ℝ D 0 := by dsimp [D];fun_prop
  have d0 : D 0=b 0^2 := by simp [D]
  have pos : 0<D 0 := d0.symm ▸ sq_pos_of_ne_zero slope.ne
  have near := hd.continuousAt.eventually (Ioi_mem_nhds pos)
  have hs : AnalyticAt ℝ (fun m => sqrt (D m)) 0 := by
    have reg : AnalyticAt ℝ (fun m => exp (log (D m)/2)) 0 := by fun_prop (disch := assumption)
    apply reg.congr
    filter_upwards [near] with m hm
    have h := Real.exp_log (show 0<D m from hm)
    have sq : exp (log (D m)/2)^2=D m := by rw [←Real.exp_nat_mul];convert h using 2 <;> push_cast <;> ring
    exact (Real.sqrt_sq (Real.exp_pos _).le).symm.trans (congrArg sqrt sq)
  have reg : AnalyticAt ℝ A 0 := by dsimp [A];fun_prop (disch := positivity)
  refine ⟨reg,?_,?_⟩
  · dsimp [A];rw [d0,sqrt_sq_eq_abs,abs_of_neg slope];field_simp [lead.ne'];ring
  · filter_upwards [near,hg.continuousAt.eventually_ne lead.ne'] with m hm hgm
    dsimp only [A]
    have ss := Real.sq_sqrt (le_of_lt (show 0<D m from hm))
    generalize sqrt (D m) = s at ss ⊢
    dsimp only [D] at ss
    field_simp [hgm]
    linear_combination ss

end JacobiConcrete.FirstCaustic
