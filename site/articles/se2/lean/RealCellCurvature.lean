import SE2Conjugate.RealCellRange
import Mathlib.Analysis.Calculus.DerivativeTest

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

private abbrev Plane := ℝ×ℝ

private theorem endpoint_smooth (n : ℝ) {w : Plane} (hk : w.1∈Ioo 0 1) :
    ContDiffAt ℝ ∞ (Function.uncurry (cellU n)) w ∧
    ContDiffAt ℝ ∞ (Function.uncurry (cellV n)) w ∧
    ContDiffAt ℝ ∞ (Function.uncurry (cellAlpha n)) w := by
  obtain ⟨fa,ea⟩ := AnalyticElliptic.incomplete_analytic hk
  obtain ⟨fc,ec⟩ := AnalyticElliptic.incomplete_analytic (w:=(w.1,π/2)) hk
  have fixed : ContDiffAt ℝ ∞ (fun z : Plane => (z.1,π/2)) w := contDiffAt_fst.prodMk contDiffAt_const
  have F : ContDiffAt ℝ ∞ (fun z : Plane => firstIntegral z.1 z.2) w := fa.contDiffAt
  have E : ContDiffAt ℝ ∞ (fun z : Plane => secondIntegral z.1 z.2) w := ea.contDiffAt
  have Kc : ContDiffAt ℝ ∞ (fun z : Plane => K z.1) w := by
    have H := (show ContDiffAt ℝ ∞ (fun z : Plane => firstIntegral z.1 z.2) (w.1,π/2) from fc.contDiffAt).comp w fixed
    exact H
  have Ec : ContDiffAt ℝ ∞ (fun z : Plane => Floquet.E z.1) w := by
    have H := (show ContDiffAt ℝ ∞ (fun z : Plane => secondIntegral z.1 z.2) (w.1,π/2) from ec.contDiffAt).comp w fixed
    exact H
  have Q : ContDiffAt ℝ ∞ (fun z : Plane => cellQ n z.1 z.2) w := ((contDiffAt_const.mul (Kc.sub Ec)).add F).sub E
  have En : ContDiffAt ℝ ∞ (fun z : Plane => cellE n z.1 z.2) w := (contDiffAt_const.mul Ec).add E
  have S : ContDiffAt ℝ ∞ (fun z : Plane => speed z.1 z.2) w := by
    unfold speed; fun_prop (disch := exact (radicand_pos w.1 hk.1 hk.2 w.2).ne')
  have den := (speed_pos w.1 hk.1 hk.2 w.2).ne'
  have gap : 1-w.1^2≠0 := by nlinarith [hk.1,hk.2]
  refine ⟨?_,?_,?_⟩
  · unfold Function.uncurry cellU; fun_prop (disch := first | exact gap | exact den)
  · unfold Function.uncurry cellV; fun_prop (disch := exact den)
  · unfold Function.uncurry cellAlpha; fun_prop

private def partialA (f : Plane → ℝ) (p : Plane) := fderiv ℝ f p (0,1)

private theorem partialA_eq {f : Plane → ℝ} {k A : ℝ} (h : DifferentiableAt ℝ f (k,A)) :
    partialA f (k,A)=deriv (fun y => f (k,y)) A :=
  (h.hasFDerivAt.comp_hasDerivAt A ((hasDerivAt_const A k).prodMk (hasDerivAt_id' A))).deriv.symm

private theorem curve_derivative {f : Plane → ℝ} {a : ℝ → ℝ} {k : ℝ}
    (h : DifferentiableAt ℝ f (k,a k)) (ha : DifferentiableAt ℝ a k) :
    HasDerivAt (fun x => f (x,a x))
      (deriv (fun x => f (x,a k)) k + deriv (fun y => f (k,y)) (a k)*deriv a k) k := by
  let L := fderiv ℝ f (k,a k)
  have ex := h.hasFDerivAt.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk (hasDerivAt_const k (a k)))
  have ey := partialA_eq h
  apply (h.hasFDerivAt.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk ha.hasDerivAt)).congr_deriv
  change L (1,deriv a k)=_
  rw [show ((1,deriv a k):Plane)=(1,0)+deriv a k • ((0,1):Plane) by ext <;> simp,map_add,map_smul]
  change L (1,0)+deriv a k * partialA f (k,a k)=_
  rw [ey,mul_comm (deriv a k)]
  exact congrArg (· + _) ex.deriv.symm

/-- At the critical point the fixed-target level is a smooth graph of
amplitude over modulus. The graph covers all nearby points of that level. -/
theorem critical_level_graph {k n : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n) :
    let A := criticalAmplitude n k
    ∃ a : ℝ → ℝ, a k=A ∧ ContDiffAt ℝ ∞ a k ∧
      (∀ᶠ x in 𝓝 k, cellV n x (a x)=criticalTarget n k) ∧
      ∀ᶠ p : Plane in 𝓝 (k,A), cellV n p.1 p.2=criticalTarget n k ↔ a p.1=p.2 := by
  intro A
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec hk hn
  let V := Function.uncurry (cellV n)
  have H := (endpoint_smooth n (w:=(k,A)) hk).2.1
  let L := fderiv ℝ V (k,A)
  have va := (real_cell_root_v_rate hk hn (Ioo_subset_Icc_self strip) positive zero).2.2
  have dy : L (0,1)≠0 := by
    change partialA V (k,A)≠0
    rw [partialA_eq (H.differentiableAt (by decide))]; exact va.ne'
  have inv : (L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L (0,1)) dy),?_⟩
    ext; change 1*L (0,1)=L (0,1); rw [one_mul]
  exact ⟨H.implicitFunction (by decide) inv,H.implicitFunction_apply_self (by decide) inv,
    H.contDiffAt_implicitFunction (by decide) inv,H.eventually_apply_implicitFunction (by decide) inv,
    H.eventually_apply_eq_iff_implicitFunction (by decide) inv⟩

/-- On a regular fixed-target graph the signed derivative of the first
endpoint coordinate is exactly the restricted determinant divided by −v_A. -/
theorem fixed_target_u_rate {k n : ℝ} {a : ℝ → ℝ} (hk : k∈Ioo 0 1)
    (smooth : DifferentiableAt ℝ a k) (v : ℝ)
    (level : ∀ᶠ x in 𝓝 k, cellV n x (a x)=v) (reg : deriv (cellV n k) (a k)≠0) :
    HasDerivAt (fun x => cellU n x (a x))
      (-(k^2*cellAlpha n k (a k))/(√(1-k^2)*speed k (a k)^2*deriv (cellV n k) (a k))) k := by
  have M := endpoint_smooth n (w:=(k,a k)) hk
  have V := curve_derivative (M.2.1.differentiableAt (by decide)) smooth
  have stationary := (V.congr_of_eventuallyEq (show (fun _ => v) =ᶠ[𝓝 k] _ from Filter.EventuallyEq.symm level)).unique (hasDerivAt_const k v)
  change deriv (fun x => cellV n x (a k)) k + deriv (cellV n k) (a k)*deriv a k=0 at stationary
  have det := real_cell_restricted_determinant hk n (a k)
  apply (curve_derivative (M.1.differentiableAt (by decide)) smooth).congr_deriv
  change deriv (fun x => cellU n x (a k)) k+deriv (cellU n k) (a k)*deriv a k=_
  have h := (sqrt_pos.mpr (show 0<1-k^2 by nlinarith [hk.1,hk.2])).ne'
  have d := (speed_pos k hk.1 hk.2 (a k)).ne'
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero h (pow_ne_zero 2 d)) reg)).mpr
  field_simp [h,d] at det
  linear_combination -(det) + √(1-k^2)*speed k (a k)^2*deriv (cellU n k) (a k)*stationary

/-- The level graph crosses the determinant zero with negative derivative. -/
theorem critical_level_alpha_rate {k n : ℝ} {a : ℝ → ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n)
    (center : a k=criticalAmplitude n k) (smooth : DifferentiableAt ℝ a k)
    (level : ∀ᶠ x in 𝓝 k, cellV n x (a x)=criticalTarget n k) :
    let A := a k
    HasDerivAt (fun x => cellAlpha n x (a x))
      (-(deriv (cellAlpha n k) A * deriv (criticalTarget n) k)/deriv (cellV n k) A) k := by
  intro A
  have maps := endpoint_smooth n (w:=(k,a k)) hk
  have mc := endpoint_smooth n (w:=(k,criticalAmplitude n k)) hk
  have motion := (criticalAmplitude_smooth hk hn).differentiableAt (by decide)
  have V := curve_derivative (maps.2.1.differentiableAt (by decide)) smooth
  have Vr := curve_derivative (mc.2.1.differentiableAt (by decide)) motion
  have Xr := curve_derivative (mc.2.2.differentiableAt (by decide)) motion
  have Z := (V.congr_of_eventuallyEq (Filter.EventuallyEq.symm level)).unique (hasDerivAt_const k (criticalTarget n k))
  have roots : (fun x => cellAlpha n x (criticalAmplitude n x)) =ᶠ[𝓝 k] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with x hx using (criticalAmplitude_spec hx hn).2.2
  have X := (Xr.congr_of_eventuallyEq roots.symm).unique (hasDerivAt_const k (0:ℝ))
  have T := Vr.deriv
  change deriv (criticalTarget n) k = deriv (fun x => cellV n x (criticalAmplitude n k)) k +
    deriv (cellV n k) (criticalAmplitude n k)*deriv (criticalAmplitude n) k at T
  change deriv (fun x => cellAlpha n x (criticalAmplitude n k)) k +
    deriv (cellAlpha n k) (criticalAmplitude n k)*deriv (criticalAmplitude n) k=0 at X
  change deriv (fun x => cellV n x (a k)) k+deriv (cellV n k) (a k)*deriv a k=0 at Z
  rw [←center] at T X
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec hk hn
  have va := (real_cell_root_v_rate hk hn (Ioo_subset_Icc_self strip) positive zero).2.2
  rw [←center] at va
  apply (curve_derivative (maps.2.2.differentiableAt (by decide)) smooth).congr_deriv
  apply (eq_div_iff va.ne').mpr
  change (deriv (fun x => cellAlpha n x (a k)) k+deriv (cellAlpha n k) (a k)*deriv a k)*deriv (cellV n k) (a k)=_
  linear_combination deriv (cellV n k) (a k)*X + deriv (cellAlpha n k) (a k)*(T+Z)

theorem critical_level_curvature {k n : ℝ} {a : ℝ → ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n)
    (center : a k=criticalAmplitude n k) (smooth : ContDiffAt ℝ ∞ a k)
    (level : ∀ᶠ x in 𝓝 k, cellV n x (a x)=criticalTarget n k) :
    let u := fun x => cellU n x (a x)
    let A := a k
    let curvature := k^2*deriv (cellAlpha n k) A*deriv (criticalTarget n) k /
      (√(1-k^2)*speed k A^2*(deriv (cellV n k) A)^2)
    deriv u k=0 ∧ HasDerivAt (deriv u) curvature k ∧ 0<curvature ∧ IsLocalMin u k := by
  intro u A curvature
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec hk hn
  have va := (real_cell_root_v_rate hk hn (Ioo_subset_Icc_self strip) positive zero).2.2
  have alpha := (real_cell_root_derivative hk zero).deriv
  have floor := real_cell_energy_floor hk hn strip.1.le
  have ep : 0<cellE n k (criticalAmplitude n k) := by nlinarith [neg_one_le_sin (criticalAmplitude n k),hk.1,hk.2]
  have dp := speed_pos k hk.1 hk.2 (a k)
  have gap : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have xa : 0<deriv (cellAlpha n k) (a k) := by
    rw [center,alpha];exact div_pos (mul_pos ep positive) (mul_pos hk.1 (speed_pos k hk.1 hk.2 _))
  rw [←center] at va zero
  have S := smooth.differentiableAt (by decide)
  have R := fixed_target_u_rate hk S _ level va.ne'
  have first : deriv u k=0 := by rw [show deriv u k=_ from R.deriv,zero];ring
  have maps := endpoint_smooth n (w:=(k,a k)) hk
  let V := Function.uncurry (cellV n)
  let W := fun x => -(x^2)/(√(1-x^2)*speed x (a x)^2*partialA V (x,a x))
  have pv : partialA V (k,a k)=deriv (cellV n k) (a k) := partialA_eq (maps.2.1.differentiableAt (by decide))
  have pa : ContDiffAt ℝ 1 (partialA V) (k,a k) :=
    (maps.2.1.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  have pair : ContDiffAt ℝ 1 (fun x => (x,a x)) k := contDiffAt_id.prodMk (smooth.of_le (by decide))
  have along := pa.comp k pair
  have along' : ContDiffAt ℝ 1 (fun x => partialA V (x,a x)) k := along
  have speedS : ContDiffAt ℝ 1 (fun x => speed x (a x)) k := by
    have sa := smooth.of_le (show (1:WithTop ℕ∞)≤∞ by decide)
    unfold speed; fun_prop (disch := exact (radicand_pos k hk.1 hk.2 (a k)).ne')
  have Wsmooth : ContDiffAt ℝ 1 W k := by
    unfold W; fun_prop (disch := first | exact gap.ne' | exact (mul_ne_zero (mul_ne_zero (sqrt_pos.mpr gap).ne' (pow_ne_zero 2 dp.ne')) (pv.trans_gt va).ne'))
  have regular := along'.continuousAt.eventually_ne (pv.trans_gt va).ne'
  have localS := (smooth.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)
  have formula : deriv u =ᶠ[𝓝 k] (fun x => W x * cellAlpha n x (a x)) := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2,regular,localS,level.eventually_nhds] with x hx hv hs hl
    have p : partialA V (x,a x)=deriv (cellV n x) (a x) := partialA_eq ((endpoint_smooth n hx).2.1.differentiableAt (by decide))
    rw [p] at hv
    have ru := fixed_target_u_rate hx (hs.differentiableAt (by decide)) _ hl hv
    change deriv (fun y => cellU n y (a y)) x=_
    rw [ru.deriv];dsimp only [W];rw [p];ring
  have ar := critical_level_alpha_rate hk hn center S level
  have second : HasDerivAt (deriv u) curvature k := by
    apply (((Wsmooth.differentiableAt (by decide)).hasDerivAt.mul ar).congr_of_eventuallyEq formula).congr_deriv
    rw [zero];dsimp only [W,curvature,A];rw [pv]
    field_simp [va.ne',dp.ne',(sqrt_pos.mpr gap).ne'];ring
  have pos : 0<curvature := div_pos (mul_pos (mul_pos (sq_pos_of_pos hk.1) xa) (critical_root_rates_positive hk hn).2)
    (mul_pos (mul_pos (sqrt_pos.mpr gap) (sq_pos_of_pos dp)) (sq_pos_of_pos va))
  exact ⟨first,second,pos,isLocalMin_of_deriv_deriv_pos (second.deriv.symm ▸ pos) first R.continuousAt⟩

/-- For every positive target there is just one determinant zero in the
physical strip. At that point the first coordinate attains a local minimum
on the entire fixed-target level, including all its nearby representatives. -/
theorem fixed_target_unique_critical_minimum {n v : ℝ} (hn : 1≤n) (hv : 0<v) :
    ∃ p : ℝ×ℝ, p.1∈Ioo 0 1 ∧ p.2∈Icc (-(π/2)) π ∧ cellV n p.1 p.2=v ∧
      cellAlpha n p.1 p.2=0 ∧ IsLocalMinOn (Function.uncurry (cellU n))
        {z : ℝ×ℝ | cellV n z.1 z.2=v} p ∧
      ∀ z : ℝ×ℝ, z.1∈Ioo 0 1 → z.2∈Icc (-(π/2)) π → cellV n z.1 z.2=v →
        cellAlpha n z.1 z.2=0 → z=p := by
  obtain ⟨k,hk,value⟩ := (criticalTarget_range hn).surjOn hv
  let A := criticalAmplitude n k
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec hk hn
  obtain ⟨a,center,smooth,level,graph⟩ := critical_level_graph hk hn
  have minimum := (critical_level_curvature hk hn center smooth level).2.2.2
  have near : ∀ᶠ p : ℝ×ℝ in 𝓝 (k,A), cellU n k (a k) ≤ cellU n p.1 (a p.1) :=
    (continuousAt_fst (p:=(k,A))).tendsto.eventually (p:=fun x => cellU n k (a k) ≤ cellU n x (a x)) minimum
  have localMin : IsLocalMinOn (Function.uncurry (cellU n)) {z : ℝ×ℝ | cellV n z.1 z.2=v} (k,A) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds graph,nhdsWithin_le_nhds near] with p onLevel hg h
    change cellV n p.1 p.2=v at onLevel
    have eq := hg.mp (onLevel.trans value.symm)
    change cellU n k A≤cellU n p.1 p.2
    simpa only [center,eq] using h
  refine ⟨(k,A),hk,Ioo_subset_Icc_self strip,value,zero,localMin,?_⟩
  rintro ⟨x,y⟩ hx hy levelAt root
  have spec := criticalAmplitude_spec hx hn
  have angle : y=criticalAmplitude n x := (real_cell_unique_root hx hn).unique
    ⟨hy,levelAt.symm ▸ hv,root⟩ ⟨Ioo_subset_Icc_self spec.1,spec.2⟩
  have modEq := (criticalTarget_range hn).injOn hx hk (show criticalTarget n x=criticalTarget n k by
    change cellV n x (criticalAmplitude n x)=_; rw [←angle];exact levelAt.trans value.symm)
  exact Prod.ext modEq (angle.trans (congrArg (criticalAmplitude n) modEq))

/-- At fixed modulus the second endpoint coordinate is affine in the
first, which cancels its amplitude derivative from this minor. -/
theorem real_cell_label_minor {k : ℝ} (hk : k∈Ioo 0 1) (n A : ℝ) :
    let d := speed k A
    let h := √(1-k^2)
    deriv (fun l => cellU l k A) n*deriv (cellV n k) A -
      deriv (cellU n k) A*deriv (fun l => cellV l k A) n =
      2*(K k-Floquet.E k)*h*k*(cos A*d-cellQ n k A*sin A)/d^2 := by
  intro d h
  let G := 2*(K k-Floquet.E k)
  have dp : d≠0 := (speed_pos k hk.1 hk.2 A).ne'
  have hp : h≠0 := (sqrt_pos.mpr (show 0<1-k^2 by nlinarith [hk.1,hk.2])).ne'
  have qn : HasDerivAt (fun l => cellQ l k A) G n := by
    apply (((((hasDerivAt_id' n).const_mul 2).mul_const (K k-Floquet.E k)).add_const _).sub_const _).congr_deriv
    dsimp [G];ring
  have un := ((qn.const_mul h).div_const d).deriv
  have vn := (((((qn.mul_const (cos A)).div_const d).const_add (sin A)).const_mul k)).deriv
  have U : DifferentiableAt ℝ (cellU n k) A := by
    exact (endpoint_smooth n (w:=(k,A)) hk).1.differentiableAt (by decide) |>.comp A (differentiableAt_const k |>.prodMk differentiableAt_id)
  have rewriteV : cellV n k = fun y => k*(sin y+cos y*cellU n k y/h) := by
    funext y;unfold cellV cellU;change k*(_+_)=k*(_+cos y*(h*cellQ n k y/speed k y)/h)
    field_simp [hp,(speed_pos k hk.1 hk.2 y).ne']
  have va := (((hasDerivAt_sin A).add (((hasDerivAt_cos A).mul U.hasDerivAt).div_const h)).const_mul k).deriv
  rw [show deriv (fun l => cellU l k A) n=_ from un, show deriv (fun l => cellV l k A) n=_ from vn,rewriteV,
    show deriv (fun y => k*(sin y+cos y*cellU n k y/h)) A=_ from va]
  change h*G/d*(k*(cos A+((-sin A)*(h*cellQ n k A/d)+cos A*deriv (cellU n k) A)/h))-
    deriv (cellU n k) A*(k*(G*cos A/d))=G*h*k*(cos A*d-cellQ n k A*sin A)/d^2
  field_simp [dp,hp];ring

/-- After eliminating the change in amplitude, the label contribution at
a critical point is a strictly positive multiple of the elliptic drift. -/
theorem critical_label_quotient {k n : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n) :
    let A := criticalAmplitude n k
    let d := speed k A
    let B := d^3+k^2*cos A*cellE n k A*sin A
    let slope := 2*(K k-Floquet.E k)*√(1-k^2)*d^2/B
    (deriv (fun l => cellU l k A) n*deriv (cellV n k) A -
      deriv (cellU n k) A*deriv (fun l => cellV l k A) n)/deriv (cellV n k) A = slope ∧ 0<slope := by
  intro A d B slope
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec hk hn
  obtain ⟨pD,_,_,_,edge⟩ := real_cell_root_identities hk hn strip.1.le positive zero
  obtain ⟨pB,rate,_⟩ := real_cell_root_v_rate hk hn (Ioo_subset_Icc_self strip) positive zero
  have dp := speed_pos k hk.1 hk.2 A
  have drift : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)
  have h := sqrt_pos.mpr (show 0<1-k^2 by nlinarith [hk.1,hk.2])
  refine ⟨?_,div_pos (mul_pos (mul_pos (mul_pos (by norm_num) drift) h) (sq_pos_of_pos dp)) pB⟩
  rw [real_cell_label_minor hk n A,edge,rate.deriv]
  let D := cos A*d+cellE n k A*sin A
  change 0<D at pD
  change 0<B at pB
  change 0<d at dp
  change 2*(K k-Floquet.E k)*√(1-k^2)*k*(d^2/D)/d^2/(k*B/(d^2*D))=2*(K k-Floquet.E k)*√(1-k^2)*d^2/B
  field_simp [dp.ne',pB.ne',pD.ne',hk.1.ne']

end SE2Inverse.ZeroHeading
