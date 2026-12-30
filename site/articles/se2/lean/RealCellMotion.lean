import SE2Conjugate.RealCellRates
import SE2Conjugate.AnalyticElliptic
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

/-- The selected positive-target root on the physical strip. -/
def criticalAmplitude (n k : ℝ) : ℝ :=
  if h : k∈Ioo (0:ℝ) 1 ∧ 1≤n then (real_cell_unique_root h.1 h.2).exists.choose else 0

theorem criticalAmplitude_spec {k n : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n) :
    let A := criticalAmplitude n k
    A∈Ioo (-(π/2)) π ∧ 0<cellV n k A ∧ cellAlpha n k A=0 := by
  intro A
  have prop := (real_cell_unique_root hk hn).exists.choose_spec
  change _ ∧ _ ∧ _ at prop
  have eq : A=(real_cell_unique_root hk hn).exists.choose := dif_pos ⟨hk,hn⟩
  rw [eq]
  obtain ⟨L,l,R,r,_,_,region⟩ := real_cell_positive_interval hk hn
  have inner := (region _ prop.1).mp prop.2.1
  exact ⟨⟨l.1.trans inner.1,inner.2.trans r.2⟩,prop.2⟩

private abbrev Z := ℝ×ℝ

private theorem cell_maps_smooth (n : ℝ) {w : Z} (hk : w.1∈Ioo 0 1) :
    ContDiffAt ℝ ∞ (Function.uncurry (cellAlpha n)) w ∧
    ContDiffAt ℝ ∞ (Function.uncurry (cellV n)) w ∧
    ContDiffAt ℝ ∞ (fun z : Z => cellE n z.1 z.2 + cellQ n z.1 z.2) w := by
  obtain ⟨fa,ea⟩ := AnalyticElliptic.incomplete_analytic hk
  obtain ⟨fc,ec⟩ := AnalyticElliptic.incomplete_analytic (w:=(w.1,π/2)) hk
  have fixed : ContDiffAt ℝ ∞ (fun z : Z => (z.1,π/2)) w := contDiffAt_fst.prodMk contDiffAt_const
  have F : ContDiffAt ℝ ∞ (fun z : Z => firstIntegral z.1 z.2) w := fa.contDiffAt
  have E : ContDiffAt ℝ ∞ (fun z : Z => secondIntegral z.1 z.2) w := ea.contDiffAt
  have Kc : ContDiffAt ℝ ∞ (fun z : Z => K z.1) w := by
    have composed := (show ContDiffAt ℝ ∞ (fun z : Z => firstIntegral z.1 z.2) (w.1,π/2) from fc.contDiffAt).comp w fixed
    exact composed
  have Ec : ContDiffAt ℝ ∞ (fun z : Z => Floquet.E z.1) w := by
    have composed := (show ContDiffAt ℝ ∞ (fun z : Z => secondIntegral z.1 z.2) (w.1,π/2) from ec.contDiffAt).comp w fixed
    exact composed
  have Q : ContDiffAt ℝ ∞ (fun z : Z => cellQ n z.1 z.2) w := ((contDiffAt_const.mul (Kc.sub Ec)).add F).sub E
  have En : ContDiffAt ℝ ∞ (fun z : Z => cellE n z.1 z.2) w := (contDiffAt_const.mul Ec).add E
  have S : ContDiffAt ℝ ∞ (fun z : Z => speed z.1 z.2) w := by
    unfold speed; fun_prop (disch := exact (radicand_pos w.1 hk.1 hk.2 w.2).ne')
  refine ⟨?_,?_,En.add Q⟩
  · unfold Function.uncurry cellAlpha
    fun_prop
  · unfold Function.uncurry cellV
    fun_prop (disch := exact (speed_pos w.1 hk.1 hk.2 w.2).ne')

/-- Uniqueness identifies the smooth implicit branch with the selected
physical root throughout the open modulus interval. -/
theorem criticalAmplitude_smooth {k n : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n) :
    ContDiffAt ℝ ∞ (criticalAmplitude n) k := by
  let A := criticalAmplitude n k
  let X := Function.uncurry (cellAlpha n)
  obtain ⟨strip,pos,root⟩ := criticalAmplitude_spec hk hn
  have M := cell_maps_smooth n (w:=(k,A)) hk
  have C : ContDiffAt ℝ ∞ X (k,A) := M.1
  let D := fderiv ℝ X (k,A)
  have tangent := (C.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt A
    ((hasDerivAt_const A k).prodMk (hasDerivAt_id' A))
  have slope := (real_cell_root_derivative hk root).deriv
  have floor := real_cell_energy_floor hk hn strip.1.le
  have ep : 0<cellE n k A := by dsimp [A]; nlinarith [neg_one_le_sin (criticalAmplitude n k),hk.1,hk.2]
  have dy : D (0,1)≠0 := by
    have tangent_deriv : deriv (cellAlpha n k) A = D (0,1) := tangent.deriv
    rw [← tangent_deriv,slope]
    exact (div_pos (mul_pos ep pos) (mul_pos hk.1 (speed_pos k hk.1 hk.2 A))).ne'
  have inv : (D.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (D (0,1)) dy),?_⟩
    ext; change 1*D (0,1)=D (0,1); rw [one_mul]
  let g := C.implicitFunction (by decide) inv
  have smooth : ContDiffAt ℝ ∞ g k := C.contDiffAt_implicitFunction (by decide) inv
  have center : g k=A := C.implicitFunction_apply_self (by decide) inv
  have target : Tendsto (fun x => (x,g x)) (𝓝 k) (𝓝 (k,A)) := by
    rw [← center]; exact (continuousAt_id.prodMk smooth.continuousAt).tendsto
  change A∈Ioo _ _ at strip
  have interior := smooth.continuousAt.tendsto (isOpen_Ioo.mem_nhds (center.symm ▸ strip))
  have positive := (M.2.1.continuousAt.tendsto.comp target) (Ioi_mem_nhds pos)
  have equation := C.eventually_apply_implicitFunction (by decide) inv
  apply smooth.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hk.1 hk.2,interior,positive,equation] with x hx hA hv hz
  have spec := criticalAmplitude_spec hx hn
  exact (real_cell_unique_root hx hn).unique
    ⟨Ioo_subset_Icc_self spec.1,spec.2⟩ ⟨Ioo_subset_Icc_self hA,hv,hz.trans root⟩

def criticalHalfTime (n k : ℝ) :=
  k*(cellE n k (criticalAmplitude n k)+cellQ n k (criticalAmplitude n k))

def criticalTarget (n k : ℝ) := cellV n k (criticalAmplitude n k)

private theorem along_root {f : Z → ℝ} {a : ℝ → ℝ} {k fk fA : ℝ}
    (joint : DifferentiableAt ℝ f (k,a k)) (motion : DifferentiableAt ℝ a k)
    (dx : HasDerivAt (fun x => f (x,a k)) fk k)
    (dy : HasDerivAt (fun y => f (k,y)) fA (a k)) :
    HasDerivAt (fun x => f (x,a x)) (fk+fA*deriv a k) k := by
  let L := fderiv ℝ f (k,a k)
  have ex := joint.hasFDerivAt.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk (hasDerivAt_const k (a k)))
  have ey := joint.hasFDerivAt.comp_hasDerivAt (a k) ((hasDerivAt_const (a k) k).prodMk (hasDerivAt_id' (a k)))
  have hx : L (1,0)=fk := ex.unique dx
  have hy : L (0,1)=fA := ey.unique dy
  apply (joint.hasFDerivAt.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk motion.hasDerivAt)).congr_deriv
  change L (1,deriv a k)=_
  rw [show ((1,deriv a k):Z)=(1,0)+deriv a k • ((0,1):Z) by ext <;> simp,map_add,map_smul,hx,hy]
  exact congrArg (fk+·) (mul_comm ..)

private theorem root_rate_algebra {k s c d e q : ℝ}
    (kp : k≠0) (dp : d≠0) (ep : e≠0) (gap : 1-k^2≠0)
    (rad : d^2=1-k^2*s^2) (circ : c^2=1-s^2)
    (den : c*d+e*s≠0) (root : q*(c*d+e*s)=d*(c*e-d*s)) :
    let D := c*d+e*s
    let B := d^3+k^2*c*e*s
    let Qk := k*(e-s*c/d)/(1-k^2)
    let dk := -k*s^2/d
    let Xk := Qk*D + dk*(c*(q-e)+2*d*s)+(-q/k)*(q*s-c*d)
    let Tk := (e-k^2*s*c/d)/(1-k^2)
    let Vk := s+q*c/d+k*(Qk*c*d-q*c*dk)/d^2
    Tk-k*D*Xk/e^2 = d*orderingNumerator k s c d e/((1-k^2)*e^2*D) ∧
    Vk=B/(d*D)*Tk := by
  have replaceQ := (eq_div_iff den).mpr root
  subst q
  dsimp only
  constructor
  all_goals
    try unfold orderingNumerator
    field_simp [kp,dp,ep,gap,den]; ring_nf


  case' right =>
    field_simp [show d*c+s*e≠0 by rw [mul_comm d c,mul_comm s e]; exact den]
    ring_nf
  all_goals
    simp only [show d^7=d*(1-k^2*s^2)^3 by rw [←rad]; ring,
      show d^5=d*(1-k^2*s^2)^2 by rw [←rad]; ring,
      show d^4=(1-k^2*s^2)^2 by rw [←rad]; ring,
      show d^3=d*(1-k^2*s^2) by rw [←rad]; ring,rad,
      show c^4=(1-s^2)^2 by rw [←circ]; ring,
      show c^3=c*(1-s^2) by rw [←circ]; ring,circ]
    ring

/-- The derivative of the half-time along the root, and the proportional
derivative of its target. The velocity of the implicit amplitude cancels. -/
theorem critical_root_rates {k n : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n) :
    let A := criticalAmplitude n k
    let s := sin A
    let c := cos A
    let d := speed k A
    let e := cellE n k A
    let D := c*d+e*s
    let B := d^3+k^2*c*e*s
    let T := d*orderingNumerator k s c d e/((1-k^2)*e^2*D)
    HasDerivAt (criticalHalfTime n) T k ∧ HasDerivAt (criticalTarget n) (B/(d*D)*T) k := by
  intro A s c d e D B T
  let q := cellQ n k A
  let Qk := k*(e-s*c/d)/(1-k^2)
  let dk := -k*s^2/d
  let Xk := Qk*D + dk*(c*(q-e)+2*d*s)+(-q/k)*(q*s-c*d)
  let Tk := (e-k^2*s*c/d)/(1-k^2)
  let Vk := s+q*c/d+k*(Qk*c*d-q*c*dk)/d^2
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec hk hn
  obtain ⟨pd,fact,_,Xa,_⟩ := real_cell_root_identities hk hn strip.1.le positive zero
  have hd : 0<d := speed_pos k hk.1 hk.2 A
  have floor := real_cell_energy_floor hk hn strip.1.le
  have he : 0<e := by change 0<cellE n k (criticalAmplitude n k); nlinarith [neg_one_le_sin (criticalAmplitude n k),hk.1,hk.2]
  have gap : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  change 0<D at pd
  have rad : d^2=1-k^2*s^2 := speed_sq k A hk.1 hk.2
  have circ : c^2=1-s^2 := by dsimp [s,c];linarith [sin_sq_add_cos_sq A]
  have algebra := root_rate_algebra hk.1.ne' hd.ne' he.ne' gap.ne' rad circ pd.ne' fact
  change Tk-k*D*Xk/e^2=T ∧ Vk=B/(d*D)*Tk at algebra
  obtain ⟨Q,E,QA,EA⟩ := real_cell_integral_rates hk n A
  change HasDerivAt _ Qk k at Q
  have Sd := hasDerivAt_speed_modulus k A hk.1 hk.2
  change HasDerivAt _ dk k at Sd
  have X : HasDerivAt (fun x => cellAlpha n x A) Xk k := by
    apply ((((Sd.const_mul c).mul (Q.sub E)).add (((Sd.pow 2).add (E.mul Q)).const_mul s))).congr_deriv
    change c*dk*(q-e)+c*d*(Qk-(-q/k))+s*(2*d^1*dk+((-q/k)*q+e*Qk))=_
    dsimp [Xk,D];ring
  have maps := cell_maps_smooth n (w:=(k,A)) hk
  have motion := (criticalAmplitude_smooth hk hn).differentiableAt (by decide)
  have CX := along_root (f:=Function.uncurry (cellAlpha n)) (maps.1.differentiableAt (by decide)) motion X Xa
  have always : (fun x => cellAlpha n x (criticalAmplitude n x)) =ᶠ[𝓝 k] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with x hx using (criticalAmplitude_spec hx hn).2.2
  have stationary := (CX.congr_of_eventuallyEq always.symm).unique (hasDerivAt_const k (0:ℝ))
  let a := deriv (criticalAmplitude n) k
  change Xk+e^2/(d*D)*a=0 at stationary
  have da : a= -(d*D*Xk)/e^2 := by
    field_simp [hd.ne',pd.ne'] at stationary
    apply (eq_div_iff (pow_ne_zero 2 he.ne')).mpr
    linear_combination stationary
  have sum := along_root (f:=fun z => cellE n z.1 z.2+cellQ n z.1 z.2)
    (maps.2.2.differentiableAt (by decide)) motion (E.add Q) (EA.add QA)
  have time := (hasDerivAt_id' k).mul sum
  have tkid : e+q+k*(-q/k+Qk)=Tk := by
    dsimp [Qk,Tk];field_simp [hk.1.ne',gap.ne',hd.ne'];ring
  have taid : d+k^2*s^2/d=1/d := by field_simp [hd.ne'];linear_combination rad
  have timeRate : HasDerivAt (criticalHalfTime n) T k := by
    apply time.congr_deriv
    change 1*(e+q)+k*((-q/k+Qk)+(d+k^2*s^2/d)*a)=T
    rw [taid,da,←algebra.1,←tkid];field_simp [hd.ne',he.ne'];ring
  have vk : HasDerivAt (fun x => cellV n x A) Vk k := by
    exact (hasDerivAt_id' k |>.mul (((Q.mul_const c).div Sd hd.ne').const_add s)).congr_deriv (by dsimp [Vk]; ring)
  obtain ⟨_,va,_⟩ := real_cell_root_v_rate hk hn (Ioo_subset_Icc_self strip) positive zero
  refine ⟨timeRate,?_⟩
  apply (along_root (f:=Function.uncurry (cellV n)) (maps.2.1.differentiableAt (by decide)) motion vk va).congr_deriv
  change Vk+k*B/(d^2*D)*a=B/(d*D)*T
  rw [algebra.2,da,←algebra.1];field_simp [hd.ne',pd.ne',he.ne'];ring

theorem critical_root_rates_positive {k n : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n) :
    0<deriv (criticalHalfTime n) k ∧ 0<deriv (criticalTarget n) k := by
  let A := criticalAmplitude n k
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec hk hn
  obtain ⟨pd,_,_,_,_⟩ := real_cell_root_identities hk hn strip.1.le positive zero
  have I := real_cell_ordering_numerator_positive hk hn (Ioo_subset_Icc_self strip) positive zero
  have B := (real_cell_root_v_rate hk hn (Ioo_subset_Icc_self strip) positive zero).1
  have speedPos := speed_pos k hk.1 hk.2 A
  have floor := real_cell_energy_floor hk hn strip.1.le
  have energyPos : 0<cellE n k (criticalAmplitude n k) := by
    nlinarith [neg_one_le_sin (criticalAmplitude n k),hk.1,hk.2]
  have gap : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  obtain ⟨T,V⟩ := critical_root_rates hk hn
  rw [T.deriv,V.deriv]
  have timePos := div_pos (mul_pos speedPos I) (mul_pos (mul_pos gap (sq_pos_of_pos energyPos)) pd)
  exact ⟨timePos,mul_pos (div_pos B (mul_pos speedPos pd)) timePos⟩

/-- At fixed real label the critical target increases throughout the open
modulus interval, including across its zero-amplitude transition. -/
theorem criticalTarget_strictMono {n : ℝ} (hn : 1≤n) :
    StrictMonoOn (criticalTarget n) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
  · intro k hk; exact (critical_root_rates hk hn).2.continuousAt.continuousWithinAt
  · intro k hk; exact (critical_root_rates_positive (interior_subset hk) hn).2

end SE2Inverse.ZeroHeading
