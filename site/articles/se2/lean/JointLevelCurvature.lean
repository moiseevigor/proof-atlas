import SE2Conjugate.RegularEndpointMotion
import SE2Conjugate.CompactHeightErrors

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set
open scoped Topology

private abbrev Params := ℝ×ℝ×ℝ
private abbrev Domain := Params×ℝ

/-- Smoothness of the regular level in both endpoint angles, the squared
modulus and the scaled displacement, for either choice of target scaling. -/
theorem joint_level_smooth {p q : ℝ} (hb : cos p-cos q≠0) {A X W : Params → ℝ}
    (ha : ContDiffAt ℝ 3 A (0,p,q)) (hx : ContDiffAt ℝ 3 X (0,p,q)) (hw : ContDiffAt ℝ 3 W (0,p,q)) :
    ContDiffAt ℝ 3 (fun z : Domain => regularLevel z.1.2.1 z.1.2.2 z.1.1
      (A z.1) (X z.1) (W z.1) z.2) ((0,p,q),0) := by
  let o : Domain := ((0,p,q),0)
  let u := fun z : Domain => z.1.2.1
  let v := fun z : Domain => z.1.2.2
  let b := fun z : Domain => cos (u z)-cos (v z)
  let C := fun z : Domain => rotationC z.1.1 z.2
  let T := fun z : Domain => rotationT z.1.1 z.2
  let h := fun (f : Domain → ℝ) (z : Domain) => sin (f z)*C z+endpointSpeed (f z) z.1.1*T z
  let B := fun z : Domain => b z*C z-A z.1*T z
  let R := fun z => ((h v z)^2-(h u z)^2+(B z)^2)/(2*B z)
  let M := fun z => (h u z)^2+(R z)^2
  let phase := fun a r t : ℝ => a+arctan ((cos a*t-sin a*r)/(cos a*r+sin a*t))
  let P := fun z => phase (u z) (R z) (h u z)
  let Q := fun z => phase (v z) (R z-B z) (h v z)
  let Z := fun z : Domain => z.1.1*M z
  have rot : ContDiffAt ℝ 3 (fun z : Domain => (z.1.1,z.2)) o := by fun_prop
  have cr : ContDiffAt ℝ 3 C o := rotation_analytic.1.contDiffAt.comp (f:=fun z : Domain => (z.1.1,z.2)) o rot
  have tr : ContDiffAt ℝ 3 T o := rotation_analytic.2.contDiffAt.comp (f:=fun z : Domain => (z.1.1,z.2)) o rot
  have h0 (f) : h f o=sin (f o) := by simp [h,C,T,o,rotation_zero]
  have b0 : B o=cos p-cos q := by simp [B,b,u,v,C,T,o,rotation_zero]
  have r0 : R o=cos p := by
    dsimp only [R];rw [h0,h0,b0]
    apply (div_eq_iff (mul_ne_zero (by norm_num) hb)).2
    change sin q^2-sin p^2+(cos p-cos q)^2=_
    linear_combination sin_sq_add_cos_sq q-sin_sq_add_cos_sq p
  have r1 : R o-B o=cos q := by rw [r0,b0];ring
  have m0 : M o=1 := by dsimp only [M];rw [r0,h0];exact sin_sq_add_cos_sq p
  have z0 : Z o=0 := by simp [Z,o]
  have ur : ContDiffAt ℝ 3 u o := by dsimp [u];fun_prop
  have vr : ContDiffAt ℝ 3 v o := by dsimp [v];fun_prop
  have breg : ContDiffAt ℝ 3 b o := by dsimp only [b];fun_prop
  have hr {f : Domain → ℝ} (reg : ContDiffAt ℝ 3 f o) : ContDiffAt ℝ 3 (h f) o := by
    have pos : 1-o.1.1*sin (f o)^2≠0 := by simp [o]
    dsimp only [h,endpointSpeed];fun_prop
  have hu := hr ur
  have hv := hr vr
  have br : ContDiffAt ℝ 3 B o := by dsimp only [B];fun_prop
  have rr : ContDiffAt ℝ 3 R o := by
    dsimp only [R];fun_prop (disch := rw [b0];exact mul_ne_zero (by norm_num) hb)
  have mr : ContDiffAt ℝ 3 M o := by dsimp only [M];fun_prop
  have ph {r t f : Domain → ℝ} (dr : ContDiffAt ℝ 3 r o) (dt : ContDiffAt ℝ 3 t o)
      (df : ContDiffAt ℝ 3 f o) (rv : r o=cos (f o)) (tv : t o=sin (f o)) :
      ContDiffAt ℝ 3 (fun z => phase (f z) (r z) (t z)) o := by
    have nz : cos (f o)*r o+sin (f o)*t o≠0 := by rw [rv,tv,←sq,←sq,cos_sq_add_sin_sq];norm_num
    dsimp only [phase];apply df.add (Real.contDiff_arctan.contDiffAt.comp o _);fun_prop
  have pr : ContDiffAt ℝ 3 P o := ph rr hu ur r0 (h0 u)
  have qr : ContDiffAt ℝ 3 Q o := ph (rr.sub br) hv vr r1 (h0 v)
  have zr : ContDiffAt ℝ 3 Z o := by dsimp only [Z];fun_prop
  have bound : |Z o|<1 := by rw [z0];norm_num
  have jr := (normalized_arc_analytic (w:=(Z o,P o,Q o)) bound).contDiffAt (n:=3) |>.comp o (zr.prodMk (pr.prodMk qr))
  have lr := (normalized_length_analytic bound).contDiffAt (n:=3) |>.comp o zr
  have lm : normalizedLength (Z o)≠0 := by rw [z0,normalized_length_at_zero];exact pi_ne_zero
  change ContDiffAt ℝ 3 (fun z : Domain => ((X z.1*C z+W z.1*b z*T z)/M z-W z.1*
    normalizedArc (Z z) (P z) (Q z))/normalizedLength (Z z)) o
  apply ContDiffAt.div _ lr lm
  apply ContDiffAt.sub _ ((hw.comp o contDiffAt_fst).mul jr)
  apply ContDiffAt.div _ mr (by rw [m0];norm_num)
  fun_prop

theorem joint_vertical_curvature {x : Params} {F : Domain → ℝ} (reg : ContDiffAt ℝ 3 F (x,0)) :
    ContDiffAt ℝ 1 (fun t : Params => iteratedDeriv 2 (fun w => F (t,w)) 0) x := by
  let V := fun (f : Domain → ℝ) (z : Domain) => deriv (fun w => f (z.1,w)) z.2
  have step {n : ℕ} (f : Domain → ℝ) (h : ContDiffAt ℝ (n+1) f (x,0)) :
      ContDiffAt ℝ n (V f) (x,0) := by
    have H : ContDiffAt ℝ (n+1) (Function.uncurry (fun (z : Domain) w => f (z.1,w))) ((x,0),0) :=
      h.comp (f:=fun t : Domain×ℝ => (t.1.1,t.2)) _ ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    change ContDiffAt ℝ n (fun z : Domain => (fderiv ℝ (fun w => f (z.1,w)) z.2) 1) (x,0)
    exact (H.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)).clm_apply contDiffAt_const
  have H := step (n:=1) (V F) (step (n:=2) F reg)
  have D := H.comp (f:=fun t : Params => (t,(0:ℝ))) x (contDiffAt_id.prodMk contDiffAt_const)
  have eqn : (fun t : Params => iteratedDeriv 2 (fun w => F (t,w)) 0) = (V (V F) ∘ fun t : Params => (t,0)) := by
    funext t;simp only [iteratedDeriv_succ,iteratedDeriv_zero];rfl
  rw [eqn];exact D

def innerLevelFamily (z : Domain) :=
  regularLevel z.1.2.1 z.1.2.2 z.1.1 (z.1.1*innerTargetFormula z.1) (innerTargetFormula z.1) 1 z.2
def outerLevelFamily (z : Domain) :=
  regularLevel z.1.2.1 z.1.2.2 z.1.1 (outerTargetFormula z.1) (outerTargetFormula z.1) z.1.1 z.2

def sliceCurvature (F : Domain → ℝ) (x : Params) := iteratedDeriv 2 (fun w => F (x,w)) 0

theorem critical_level_families_smooth {p q : ℝ} (sep : 0<cos p-cos q) (arc : 0<sin (q-p)) :
    ContDiffAt ℝ 3 innerLevelFamily ((0,p,q),0) ∧
    (cos p*cos q<0 → ContDiffAt ℝ 3 outerLevelFamily ((0,p,q),0)) := by
  have roots := joint_critical_targets sep arc
  have X : ContDiffAt ℝ 3 innerTargetFormula (0,p,q) := roots.1.contDiffAt
  refine ⟨joint_level_smooth sep.ne' (contDiffAt_fst.mul X) X contDiffAt_const,?_⟩
  intro opp
  have A : ContDiffAt ℝ 3 outerTargetFormula (0,p,q) := (roots.2 opp).contDiffAt
  exact joint_level_smooth sep.ne' A A contDiffAt_fst

private def chart (x : Params) : Params := (x.1,x.2.1-x.2.2,x.2.1+x.2.2)

private theorem dom {μ η : ℝ} (hm : μ∈Ioo 0 π) (he : η∈Ioo 0 (π/2)) :
    0<cos (μ-η)-cos (μ+η) ∧ 0<sin ((μ+η)-(μ-η)) := by
  have sm := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have se := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2,pi_pos])
  constructor
  · rw [cos_sub,cos_add];linarith [mul_pos sm se]
  · rw [show μ+η-(μ-η)=2*η by ring];exact sin_pos_of_pos_of_lt_pi (by linarith [he.1]) (by linarith [he.2])

private theorem inner_curvature_center {y : ℝ×ℝ}
    (ad : y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2))
    (val : innerTargetFormula (0,y.1-y.2,y.1+y.2)=criticalScale y.1 y.2) :
    sliceCurvature innerLevelFamily (0,y.1-y.2,y.1+y.2)= -(sin y.2)^3/(2*π*sin y.1^2*cos y.2) := by
  let p := y.1-y.2
  let q := y.1+y.2
  have ce := cos_pos_of_mem_Ioo (x:=y.2) ⟨by linarith [ad.2.1,pi_pos],ad.2.2⟩
  have tz : ContinuousAt (limitCoordinate y.1 y.2) 0 := by unfold limitCoordinate;fun_prop
  have z0 : 0<limitCoordinate y.1 y.2 0 := by simpa [limitCoordinate] using ce
  have eqn : (fun w => innerLevelFamily ((0,p,q),w)) =ᶠ[𝓝 0] limitingLevel y.1 y.2 (criticalScale y.1 y.2) := by
    filter_upwards [tz.eventually (Ioi_mem_nhds z0)] with w hz
    change regularLevel p q 0 (0*_) _ 1 w=_
    rw [zero_mul,val];exact regular_inner_zero ad.1 ad.2 hz _
  unfold sliceCurvature
  rw [eqn.iteratedDeriv_eq 2]
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (limiting_critical_jet ad.1 ad.2).2.1.deriv

theorem compact_inner_curvature_expansion {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (adm : ∀ y∈P, y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) :
    ∃ C : ℝ, ∀ᶠ m : ℝ in 𝓝 0, 0<m → ∀ y∈P,
      let p := y.1-y.2
      let q := y.1+y.2
      let N := fixedTargetLevel p q m (innerTargetFormula (m,p,q))
      |m*iteratedDeriv 2 (fun u => N (u/sqrt m)) 0-
        (-(sin y.2)^3/(2*π*sin y.1^2*cos y.2))| ≤ C*|m| := by
  have h y (hy : y∈P) := dom (adm y hy).1 (adm y hy).2
  have sm (y) (hy : y∈P) : ContDiffAt ℝ 1 (sliceCurvature innerLevelFamily ∘ chart) (0,y) :=
    (joint_vertical_curvature (critical_level_families_smooth (h y hy).1 (h y hy).2).1).comp
      (f:=chart) (0,y) (by unfold chart;fun_prop)
  obtain ⟨C,H⟩ := compact_modulus_error hc sm
  obtain ⟨B,hB⟩ := compact_inner_target_expansion hc adm
  refine ⟨C,H.mono ?_⟩
  intro m hm hp y hy
  let p := y.1-y.2
  let q := y.1+y.2
  have val : innerTargetFormula (0,p,q)=criticalScale y.1 y.2 := by
    simpa [abs_nonpos_iff,sub_eq_zero,p,q] using hB.self_of_nhds y hy
  have bound := hm y hy
  change |sliceCurvature innerLevelFamily (m,p,q)-sliceCurvature innerLevelFamily (0,p,q)|≤_ at bound
  rw [inner_curvature_center (adm y hy) val] at bound
  unfold sliceCurvature at bound
  have phys : (fun w => innerLevelFamily ((m,p,q),w))=fixedTargetLevel p q m (innerTargetFormula (m,p,q)) :=
    funext (regular_inner_physical hp p q (innerTargetFormula (m,p,q)))
  rw [phys] at bound
  change |m*iteratedDeriv 2 _ 0-_|≤_
  rw [displacement_curvature hp]
  exact bound

private theorem outer_curvature_center {y : ℝ×ℝ}
    (ad : (y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) ∧ cos (y.1-y.2)*cos (y.1+y.2)<0) :
    let p := y.1-y.2
    let q := y.1+y.2
    let D := (3*cos y.1^2*cos y.2^2+sin y.1^2*sin y.2^2)/(2*cos p^2*cos q^2)
    sliceCurvature outerLevelFamily (0,p,q)= -outerScale p q*D/π := by
  intro p q D
  let A := outerScale p q
  have h := dom ad.1.1 ad.1.2
  have val : outerTargetFormula (0,p,q)=A := (analytic_outer_target h.1 ad.2 h.2).2.1
  have eqn : (fun w => outerLevelFamily ((0,p,q),w))=outerLevel p q A := by
    funext w
    change regularLevel p q 0 _ _ 0 w=_
    rw [regular_outer_zero,val]
  have ident : A= -sin (2*y.2)/(cos p*cos q) := by
    change -sin (q-p)/_=_
    rw [show q-p=2*y.2 by dsimp [p,q];ring]
  have jet : iteratedDeriv 2 (outerLevel p q A) 0= -A*D/π := by
    rw [ident]
    exact (outer_manuscript_peak ad.1.1 ad.1.2 ad.2).2.2.2.2.2.1
  unfold sliceCurvature;rw [eqn];exact jet

theorem compact_outer_curvature_expansion {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (adm : ∀ y∈P, (y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) ∧ cos (y.1-y.2)*cos (y.1+y.2)<0) :
    ∃ C : ℝ, ∀ᶠ m : ℝ in 𝓝 0, 0<m → ∀ y∈P,
      let p := y.1-y.2
      let q := y.1+y.2
      let A := outerScale p q
      let D := (3*cos y.1^2*cos y.2^2+sin y.1^2*sin y.2^2)/(2*cos p^2*cos q^2)
      let N := fixedTargetLevel p q m (outerTargetFormula (m,p,q)/m)
      |m^2*iteratedDeriv 2 (fun u => N (u/sqrt m)) 0-(-A*D/π)| ≤ C*|m| := by
  have h y (hy : y∈P) := dom (adm y hy).1.1 (adm y hy).1.2
  have sm (y) (hy : y∈P) : ContDiffAt ℝ 1 (sliceCurvature outerLevelFamily ∘ chart) (0,y) :=
    (joint_vertical_curvature ((critical_level_families_smooth (h y hy).1 (h y hy).2).2 (adm y hy).2)).comp
      (f:=chart) (0,y) (by unfold chart;fun_prop)
  obtain ⟨C,H⟩ := compact_modulus_error hc sm
  refine ⟨C,H.mono ?_⟩
  intro m hm hp y hy
  let p := y.1-y.2
  let q := y.1+y.2
  let A := outerScale p q
  let D := (3*cos y.1^2*cos y.2^2+sin y.1^2*sin y.2^2)/(2*cos p^2*cos q^2)
  let N := fixedTargetLevel p q m (outerTargetFormula (m,p,q)/m)
  have bound := hm y hy
  change |sliceCurvature outerLevelFamily (m,p,q)-sliceCurvature outerLevelFamily (0,p,q)|≤_ at bound
  rw [outer_curvature_center (adm y hy)] at bound
  unfold sliceCurvature at bound
  have phys : (fun w => outerLevelFamily ((m,p,q),w))=(fun w => m*N w) :=
    funext (regular_outer_physical hp p q (outerTargetFormula (m,p,q)))
  rw [phys,iteratedDeriv_const_mul_field,←displacement_curvature hp N] at bound
  change |m^2*iteratedDeriv 2 (fun u => N (u/sqrt m)) 0-(-A*D/π)|≤_
  simpa only [A,D,p,q,sq,mul_assoc] using bound

private theorem strict_peak {f : ℝ → ℝ} (reg : ContDiffAt ℝ 2 f 0)
    (crit : deriv f 0=0) (neg : iteratedDeriv 2 f 0<0) :
    ∀ᶠ w in 𝓝 (0:ℝ), w≠0 → f w<f 0 := by
  let c := -iteratedDeriv 2 f 0/4
  let g := fun w : ℝ => c*w^2
  have pos : 0<c := by dsimp [c];linarith
  have gr : ContDiffAt ℝ 2 g 0 := by dsimp [g];fun_prop
  have d0 : HasDerivAt g 0 0 := (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul c).congr_deriv (by norm_num)
  have df : deriv (f+g) 0=0 := by
    rw [deriv_add (reg.differentiableAt (by norm_num)) d0.differentiableAt,crit,d0.deriv,add_zero]
  have dd : iteratedDeriv 2 (f+g) 0<0 := by
    rw [iteratedDeriv_add reg gr]
    dsimp only [g];rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
    norm_num [c];linarith
  have max := isLocalMax_of_deriv_deriv_neg
    (by simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using dd) df (reg.add gr).continuousAt
  filter_upwards [max] with w h
  intro hn
  change f w+c*w^2≤f 0+c*0^2 at h
  linarith [mul_pos pos (sq_pos_of_ne_zero hn)]

private theorem nearby_peak {x : Params} {F : Domain → ℝ}
    (reg : ContDiffAt ℝ 3 F (x,0)) (neg : sliceCurvature F x<0) :
    ∀ᶠ z : Params in 𝓝 x, deriv (fun w => F (z,w)) 0=0 →
      ∀ᶠ w : ℝ in 𝓝 0, w≠0 → F (z,w)<F (z,0) := by
  have kr : ContinuousAt (sliceCurvature F) x := (joint_vertical_curvature reg).continuousAt
  have ins : ContinuousAt (fun z : Params => (z,(0:ℝ))) x := by fun_prop
  filter_upwards [kr.eventually (Iio_mem_nhds neg),ins.eventually (reg.eventually (by norm_num))] with z hz hs
  intro dc
  apply strict_peak _ dc hz
  exact (hs.of_le (by norm_num : (2:WithTop ℕ∞)≤3)).comp (f:=fun w : ℝ => (z,w)) 0 (contDiffAt_const.prodMk contDiffAt_id)

private theorem compact_nearby {P : Set (ℝ×ℝ)} (hc : IsCompact P) {S : Params → Prop}
    (h : ∀ y∈P, ∀ᶠ z in 𝓝 (0,y), S z) : ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P, S (m,y) := by
  have near (y) (hy : y∈P) : {x | S x} ∈ (𝓝 (0:ℝ)) ×ˢ (𝓝 y) := by rw [←nhds_prod_eq];exact h y hy
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp (hc.mem_prod_nhdsSet_of_forall near)
  filter_upwards [hU] with m hm using fun y hy => hUV ⟨hm,subset_of_mem_nhdsSet hV hy⟩

theorem compact_inner_strict_maxima {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (adm : ∀ y∈P, y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) :
    ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P, 0<m →
      let X := innerTargetFormula (m,y.1-y.2,y.1+y.2)
      let N := fixedTargetLevel (y.1-y.2) (y.1+y.2) m X
      0<m*X ∧ deriv N 0=0 ∧ ∀ᶠ w in 𝓝 0, w≠0 → N w<N 0 := by
  obtain ⟨_,err⟩ := compact_inner_target_expansion hc adm
  apply compact_nearby hc (S:=fun z => 0<z.1 →
      let X := innerTargetFormula (chart z)
      let N := fixedTargetLevel ((chart z).2.1) ((chart z).2.2) z.1 X
      0<z.1*X ∧ deriv N 0=0 ∧ ∀ᶠ w in 𝓝 0, w≠0 → N w<N 0)
  intro y hy
  let x := chart (0,y)
  have hc' : ContinuousAt chart (0,y) := by unfold chart;fun_prop
  have ad := adm y hy
  have d := dom ad.1 ad.2
  have val : innerTargetFormula x=criticalScale y.1 y.2 := by
    simpa [abs_nonpos_iff,sub_eq_zero,x,chart] using err.self_of_nhds y hy
  have neg : sliceCurvature innerLevelFamily x<0 := (inner_curvature_center ad val).symm ▸ (limiting_critical_jet ad.1 ad.2).2.2
  have pk := nearby_peak (critical_level_families_smooth d.1 d.2).1 neg
  have xp : 0 < innerTargetFormula x := val.symm ▸ (limiting_critical_scale ad.1 ad.2).1
  have xc : ContinuousAt innerTargetFormula x := (joint_critical_targets d.1 d.2).1.continuousAt
  filter_upwards [hc'.eventually pk,hc'.eventually (joint_target_stationarity d.1 d.2),
    hc'.eventually (xc.eventually (Ioi_mem_nhds xp))] with z hmax st pos
  intro hm
  let t := chart z
  let N := fixedTargetLevel t.2.1 t.2.2 t.1 (innerTargetFormula t)
  have eqn : (fun w => innerLevelFamily (t,w))=N := funext (regular_inner_physical hm t.2.1 t.2.2 (innerTargetFormula t))
  have dc : deriv N 0=0 := (st hm).1
  refine ⟨mul_pos hm pos,dc,?_⟩
  change ∀ᶠ w in 𝓝 0, w≠0 → N w<N 0
  rw [←eqn]
  exact hmax (eqn.symm ▸ dc)

theorem compact_outer_strict_maxima {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (adm : ∀ y∈P, (y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) ∧ cos (y.1-y.2)*cos (y.1+y.2)<0) :
    ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P, 0<m →
      let A := outerTargetFormula (m,y.1-y.2,y.1+y.2)
      let N := fixedTargetLevel (y.1-y.2) (y.1+y.2) m (A/m)
      deriv N 0=0 ∧ ∀ᶠ w in 𝓝 0, w≠0 → N w<N 0 := by
  apply compact_nearby hc (S:=fun z => 0<z.1 →
      let A := outerTargetFormula (chart z)
      let N := fixedTargetLevel ((chart z).2.1) ((chart z).2.2) z.1 (A/z.1)
      deriv N 0=0 ∧ ∀ᶠ w in 𝓝 0, w≠0 → N w<N 0)
  intro y hy
  let x := chart (0,y)
  have cc : ContinuousAt chart (0,y) := by unfold chart;fun_prop
  have ad := adm y hy
  have d := dom ad.1.1 ad.1.2
  have jet := outer_manuscript_peak ad.1.1 ad.1.2 ad.2
  have ap : 0<outerScale (y.1-y.2) (y.1+y.2) := by
    unfold outerScale; exact div_pos_of_neg_of_neg (neg_lt_zero.mpr d.2) ad.2
  have neg : sliceCurvature outerLevelFamily x<0 := by
    rw [show x= (0,y.1-y.2,y.1+y.2) from rfl,outer_curvature_center ad]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ap) jet.2.1) pi_pos
  have pk := nearby_peak ((critical_level_families_smooth d.1 d.2).2 ad.2) neg
  let g := fun t : Params => (centralCoefficients t.2.1 t.2.2 t.1).2.2
  have gr : ContinuousAt g x := continuousAt_snd.comp (continuousAt_snd.comp
    (joint_critical_coefficients (w:=x) (by norm_num [x,chart]) d.1.ne').continuousAt)
  have gp : g x≠0 := by
    change (centralCoefficients _ _ 0).2.2≠0
    rw [(central_coefficients_limit _ _).2]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr pi_ne_zero) ad.2.ne) d.1.ne'
  filter_upwards [cc.eventually pk,cc.eventually (joint_target_stationarity d.1 d.2),
    cc.eventually (gr.eventually_ne gp)] with z hmax st gn
  intro hm
  let t := chart z
  let N := fixedTargetLevel t.2.1 t.2.2 t.1 (outerTargetFormula t/t.1)
  have eqn : (fun w => outerLevelFamily (t,w))=(fun w => t.1*N w) :=
    funext (regular_outer_physical hm t.2.1 t.2.2 (outerTargetFormula t))
  have dc : deriv N 0=0 := (st hm).2 gn
  refine ⟨dc,?_⟩
  have df : deriv (fun w => outerLevelFamily (t,w)) 0=0 := by rw [eqn,deriv_const_mul_field,dc,mul_zero]
  filter_upwards [hmax df] with w h
  intro hn
  have order := h hn
  change (fun u => outerLevelFamily (t,u)) w < (fun u => outerLevelFamily (t,u)) 0 at order
  rw [eqn] at order
  exact (mul_lt_mul_iff_right₀ hm).mp order

end JacobiConcrete.FirstCaustic
