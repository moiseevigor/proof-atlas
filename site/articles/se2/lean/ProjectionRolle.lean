import SE2Conjugate.SlopeLevels

noncomputable section
namespace JacobiConcrete
open Set

/-- Two source moduli with the same level coordinate would enclose a
stationary point. Nonvanishing suffices; no orientation sample is needed. -/
theorem level_coordinate_injOn {κ : ℝ} {f : ℝ → ℝ}
    (reg : ∀ k∈Ioo κ 1, deriv f k≠0) : InjOn f (Ioo κ 1) := by
  have side {x y : ℝ} (hx : x∈Ioo κ 1) (hy : y∈Ioo κ 1) (lt : x<y) : f x≠f y := by
    intro eq
    have mem : Icc x y ⊆ Ioo κ 1 := fun k h => ⟨hx.1.trans_le h.1,h.2.trans_lt hy.2⟩
    have c : ContinuousOn f (Icc x y) := fun k hk =>
      (differentiableAt_of_deriv_ne_zero (reg k (mem hk))).continuousAt.continuousWithinAt
    obtain ⟨k,hk,hz⟩ := exists_deriv_eq_zero lt c eq
    exact reg k (mem (Ioo_subset_Icc_self hk)) hz
  intro x hx y hy eq
  rcases lt_trichotomy x y with lt|same|gt
  · exact False.elim (side hx hy lt eq)
  · exact same
  · exact False.elim (side hy hx gt eq.symm)

/-- Coordinates on the fundamental patch in the scaled time parameter.
The phase is eliminated by sin² τ = r(p) on the first sheet. -/
def patchUV (J : JacobiFull) (p : ℝ) : ℝ × ℝ :=
  let r := (J.leftBracket 0).r p
  let U := J.toJacobiData.q p*Real.sqrt (1-J.k^2*r)/J.d p
  (U,U*J.patchSlope p)

theorem patchUV_eq {J : JacobiFull} {p τ : ℝ} (hp : p∈Ioo J.p0 J.p1)
    (hz : J.J2 τ p=0) (hs : 0≤J.s τ) :
    patchUV J p = (J.toJacobiData.q p*J.d τ/J.d p,
      J.k*J.toJacobiData.f1 p*J.s τ/J.d p) := by
  let B := J.leftBracket 0
  have hr := (B.J2_eq_zero_iff (Ioo_subset_Icc_self hp) τ).1 hz
  change J.s τ^2=B.r p at hr
  have sq : Real.sqrt (1-J.k^2*B.r p)=J.d τ := by
    rw [← hr,show 1-J.k^2*J.s τ^2=J.d τ^2 by linarith [J.sd τ]]
    exact Real.sqrt_sq (J.d_pos τ).le
  have pos := B.q_pos p (Ioo_subset_Icc_self hp)
  have nn : J.toJacobiData.q p*J.d τ/J.d p≠0 :=
    (div_pos (mul_pos pos (J.d_pos τ)) (J.d_pos p)).ne'
  have rat := J.patch_slope_ratio (Ioo_subset_Icc_self hp) hz hs
  change (_*Real.sqrt (1-J.k^2*B.r p)/_, _)=_
  change (_, J.toJacobiData.q p*Real.sqrt (1-J.k^2*B.r p)/J.d p*J.patchSlope p)=_
  rw [sq,← rat]
  congr 1; rw [mul_comm,div_mul_cancel₀ _ nn]

def patchSource := {v : ℝ × ℝ // ∃ hk : v.1∈Ioo (0:ℝ) 1,
  v.2∈Ioo (full v.1 hk.1 hk.2).p0 (full v.1 hk.1 hk.2).p1}

def patchProjection (v : patchSource) : ℝ × ℝ :=
  patchUV (full v.val.1 v.property.choose.1 v.property.choose.2) v.val.2

private def slopeTime (J : JacobiFull) (h : ℝ) : ℝ := by
  classical
  exact if H : ∃ p∈Ioo J.p0 J.p1, J.patchSlope p=h then H.choose else 0

def levelU (h k : ℝ) : ℝ :=
  if hk : k∈Ioo (0:ℝ) 1 then
    let J := full k hk.1 hk.2
    (patchUV J (slopeTime J h)).1 else 0

private theorem level_at_source (v : patchSource) :
    let k := v.val.1
    let J := full k v.property.choose.1 v.property.choose.2
    let p := v.val.2
    let h := J.patchSlope p
    0<h ∧ levelU h k=(patchProjection v).1 ∧ 0<(patchProjection v).1 := by
  intro k J p h
  have hp : p∈Ioo J.p0 J.p1 := v.property.choose_spec
  have hk := v.property.choose
  have lo : J.patchSlope J.p0=0 := by
    unfold JacobiFull.patchSlope JacobiData.a
    change _*(J.toJacobiData.f1 (J.pL 0)/_)*_=0
    simp [J.f1_pL]
  have lt := J.patch_slope_range.1 (left_mem_Icc.mpr J.p0_lt_p1.le) (Ioo_subset_Icc_self hp) hp.1
  rw [lo] at lt
  have ex : ∃ t∈Ioo J.p0 J.p1, J.patchSlope t=h := ⟨p,hp,rfl⟩
  have idt : slopeTime J h=p := by
    rw [slopeTime,dif_pos ex]
    exact J.patch_slope_range.1.injOn (Ioo_subset_Icc_self ex.choose_spec.1)
      (Ioo_subset_Icc_self hp) ex.choose_spec.2
  refine ⟨lt,?_,?_⟩
  · rw [levelU,dif_pos hk]; change (patchUV J (slopeTime J h)).1=_; rw [idt]; rfl
  · let B := J.leftBracket 0
    have q := B.q_pos p (Ioo_subset_Icc_self hp)
    have r := B.r_lt_one hp
    have kr : J.k^2<1 := by nlinarith [J.k_pos,J.k_lt_one]
    have rad : 0<1-J.k^2*B.r p := by nlinarith [mul_nonneg (sq_nonneg J.k) (sub_nonneg.mpr r.le)]
    exact div_pos (mul_pos q (Real.sqrt_pos.mpr rad)) (J.d_pos _)

theorem patch_injective_of_level_regular
    (reg : ∀ {h κ : ℝ}, 0<h → κ∈Ioo (0:ℝ) 1 → upperPatchSlope κ=h →
      ∀ k∈Ioo κ 1, deriv (levelU h) k≠0) : Function.Injective patchProjection := by
  intro x y eq
  let k := x.val.1
  let l := y.val.1
  let J := full k x.property.choose.1 x.property.choose.2
  let L := full l y.property.choose.1 y.property.choose.2
  let p := x.val.2
  let q := y.val.2
  let h := J.patchSlope p
  have ex := level_at_source x
  have ey := level_at_source y
  have ux := congrArg Prod.fst eq
  have vx := congrArg Prod.snd eq
  change (patchProjection x).1*h=(patchProjection y).1*L.patchSlope q at vx
  rw [← ux] at vx
  have same := mul_left_cancel₀ ex.2.2.ne' vx
  obtain ⟨κ,⟨dom,val⟩,_⟩ := unique_slope_threshold ex.1
  have in_domain (v : patchSource) (sv : (full v.val.1 v.property.choose.1 v.property.choose.2).patchSlope v.val.2=h) :
      v.val.1∈Ioo κ 1 := by
    rw [← slope_level_moduli ex.1 dom val]
    exact ⟨v.property.choose,v.val.2,v.property.choose_spec,sv⟩
  have uy : levelU h l=(patchProjection y).1 := by rw [same]; exact ey.2.1
  have k_eq : k=l := level_coordinate_injOn (reg ex.1 dom val) (in_domain x rfl) (in_domain y same.symm)
    (ex.2.1.trans (ux.trans uy.symm))
  have hp : p∈Ioo J.p0 J.p1 := x.property.choose_spec
  have hq : q∈Ioo L.p0 L.p1 := y.property.choose_spec
  have jl : J=L := by dsimp [J,L]; congr 1
  rw [← jl] at hq same
  exact Subtype.ext (Prod.ext k_eq (J.patch_slope_range.1.injOn (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hq) same))

open FirstRoot Filter Topology
open scoped Topology

theorem continuous_lower_time : Continuous (fun k : Modulus => (full k k.2.1 k.2.2).p0) := by
  let f (k : Modulus) (t : AddCircle (1:ℝ)) := rootOnTurns (k,t)
  have C : Continuous (fun k => sInf (f k '' univ)) :=
    isCompact_univ.continuous_sInf (f := f) continuous_rootOnTurns
  convert C using 1
  funext k
  let J := full k k.2.1 k.2.2
  have Kp : 0<2*K k := by linarith [show 0<K k from J.K_pos]
  have range_eq : range (f k)=range J.firstRoot := by
    ext x; constructor
    · rintro ⟨t,rfl⟩
      obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective t
      exact ⟨2*K k*y,rfl⟩
    · rintro ⟨y,rfl⟩
      refine ⟨((y/(2*K k) : ℝ) : AddCircle (1:ℝ)),?_⟩
      change J.firstRoot (2*K k*(y/(2*K k)))=_
      rw [show 2*K k*(y/(2*K k))=y by field_simp [show K k≠0 from J.K_pos.ne']]
  rw [image_univ,range_eq,J.first_root_range,csInf_Icc J.p0_lt_p1.le]

theorem patchSource_isOpen :
    IsOpen {v : ℝ × ℝ | ∃ hk : v.1∈Ioo (0:ℝ) 1,
      v.2∈Ioo (full v.1 hk.1 hk.2).p0 (full v.1 hk.1 hk.2).p1} := by
  let embed (v : Modulus × ℝ) : ℝ × ℝ := (v.1.1,v.2)
  have incl : IsOpenEmbedding embed := isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap
    (IsOpenEmbedding.id (X := ℝ))
  have A : IsOpen {v : Modulus × ℝ |
      v.2∈Ioo (full v.1.1 v.1.2.1 v.1.2.2).p0 (full v.1.1 v.1.2.1 v.1.2.2).p1} :=
    (isOpen_lt (continuous_lower_time.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_upper_time.comp continuous_fst))
  convert incl.isOpenMap _ A using 1
  ext v; constructor
  · rintro ⟨hk,hp⟩; exact ⟨(⟨v.1,hk⟩,v.2),hp,rfl⟩
  · rintro ⟨⟨k,p⟩,hp,rfl⟩; exact ⟨k.2,hp⟩

/-- Parameter-order convention for the rest of the proof: (k,p). -/
def patchH (v : ℝ × ℝ) :=
  if hk : v.1∈Ioo (0:ℝ) 1 then (full v.1 hk.1 hk.2).patchSlope v.2 else 0

def patchU (v : ℝ × ℝ) :=
  if hk : v.1∈Ioo (0:ℝ) 1 then (patchUV (full v.1 hk.1 hk.2) v.2).1 else 0

/-- The factor dH/dp in the implicit derivative is positive on the open patch. -/
theorem patchH_time_positive (v : patchSource) :
    0<deriv (fun p => patchH (v.val.1,p)) v.val.2 := by
  have h := v.property.choose
  simpa only [patchH,dif_pos h] using
    ((full v.val.1 h.1 h.2).patch_log_slope v.property.choose_spec).2

open AmplitudeChart

private abbrev Z := ℝ × ℝ
private abbrev Lift := Z × Z
private def sourcePoint (v : Z) : V3 := ![0,v.1*v.2,v.1]
private def localAmplitude (v : Z) := inverseSource (sourcePoint v) 0
private def liftPoint (v : Z) : Lift :=
  (v,localAmplitude v,secondIntegral v.1 (localAmplitude v))

private theorem localAmplitude_eq (v : Z) (hk : v.1∈Ioo (0:ℝ) 1) :
    localAmplitude v=amplitude v.1 hk.1 hk.2 v.2 := by
  simp [localAmplitude,inverseSource,sourcePoint,hk.1,hk.2,hk.1.ne']

private theorem lift_regular (v : Z) (hk : v.1∈Ioo (0:ℝ) 1) :
    HasStrictFDerivAt liftPoint (fderiv ℝ liftPoint v) v := by
  have C : ContDiffAt ℝ 1 sourcePoint v := by
    apply contDiffAt_pi.mpr
    intro i; fin_cases i <;> simp [sourcePoint] <;> fun_prop
  have dA := (hasStrictFDerivAt_apply (𝕜 := ℝ) 0 (inverseSource (sourcePoint v))).comp v
    ((inverse_source_strict _ hk.1 hk.2).comp v (C.hasStrictFDerivAt one_ne_zero))
  have di := hasStrictFDerivAt_id (𝕜 := ℝ) v
  have ds := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := v)
  have E := (hasStrictFDerivAt_secondIntegral v.1 (localAmplitude v) hk.1 hk.2).comp v (ds.prodMk dA)
  have L := di.prodMk (dA.prodMk E)
  exact L.hasFDerivAt.fderiv ▸ L

private def chartA (x : Lift) :=
  (Real.cos x.2.1*(x.2.2-x.1.2)-speed x.1.1 x.2.1*Real.sin x.2.1)/(x.1.2-x.2.2)
private def chartB (x : Lift) :=
  -(Real.cos x.2.1*x.2.2-speed x.1.1 x.2.1*Real.sin x.2.1)/x.2.2
private def chartZ (x : Lift) := chartA x*chartB x
private def chartD (x : Lift) := 1-x.1.1^2+x.1.1^2*chartZ x
private def chartH (x : Lift) := x.1.1/Real.sqrt (1-x.1.1^2)*chartA x*Real.sqrt (chartZ x)
private def chartU (x : Lift) := (x.1.2-x.2.2)*Real.sqrt (1-x.1.1^2*(chartZ x/chartD x))/speed x.1.1 x.2.1

private theorem chart_agrees (v : Z) (hk : v.1∈Ioo (0:ℝ) 1) :
    let J := full v.1 hk.1 hk.2
    let x := liftPoint v
    chartZ x=J.toJacobiData.z v.2 ∧ chartD x=J.toJacobiData.Dz v.2 ∧
    patchH v=chartH x ∧ patchU v=chartU x := by
  intro J x
  have A := localAmplitude_eq v hk
  unfold chartZ chartD chartH chartU chartZ chartD chartZ chartA chartB x liftPoint
  simp only [A,patchH,patchU,dif_pos hk]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem patch_joint_regular (v : patchSource) :
    HasStrictFDerivAt patchH (fderiv ℝ patchH v.val) v.val ∧ DifferentiableAt ℝ patchU v.val := by
  let k := v.val.1
  let p := v.val.2
  have hk := v.property.choose
  let J := full k hk.1 hk.2
  let B := J.leftBracket 0
  have hp : p∈Ioo J.p0 J.p1 := v.property.choose_spec
  let x := liftPoint v.val
  have agree := chart_agrees v.val hk
  have HA := localAmplitude_eq v.val hk
  have qq : x.1.2-x.2.2≠0 := by
    change p-secondIntegral k (localAmplitude v.val)≠0
    rw [HA]; exact (B.q_pos p (Ioo_subset_Icc_self hp)).ne'
  have ee : x.2.2≠0 := by
    change secondIntegral k (localAmplitude v.val)≠0
    rw [HA]; exact (J.toJacobiInit.eps_pos (J.p0_pos.trans hp.1)).ne'
  have rad : 0<1-x.1.1^2 := by change 0<1-k^2; have : 0<k := hk.1; have : k<1 := hk.2; nlinarith
  have sp := radicand_pos x.1.1 hk.1 hk.2 x.2.1
  have ca : ContDiffAt ℝ 1 chartA x := by
    unfold chartA speed; fun_prop (disch := first | exact sp.ne' | exact qq)
  have cb : ContDiffAt ℝ 1 chartB x := by
    unfold chartB speed; fun_prop (disch := first | exact sp.ne' | exact ee)
  have cz : ContDiffAt ℝ 1 chartZ x := ca.mul cb
  have cd : ContDiffAt ℝ 1 chartD x := by unfold chartD; fun_prop
  have zpos : 0<chartZ x := agree.1 ▸ B.z_pos hp
  have dpos : 0<chartD x := agree.2.1 ▸ B.Dz_pos' hp
  have rpos : 0<1-x.1.1^2*(chartZ x/chartD x) := by
    rw [agree.1,agree.2.1]
    change 0<1-B.k^2*B.r p
    rw [B.one_sub_k2_r hp]
    exact div_pos rad (B.Dz_pos' hp)
  have ch : ContDiffAt ℝ 1 chartH x := by
    unfold chartH; fun_prop (disch := first | exact zpos.ne' | exact rad.ne' | exact (Real.sqrt_pos.mpr rad).ne')
  have cu : ContDiffAt ℝ 1 chartU x := by
    unfold chartU speed
    fun_prop (disch := first | exact rpos.ne' | exact dpos.ne' | exact sp.ne' | exact (Real.sqrt_pos.mpr sp).ne')
  have domain : ∀ᶠ w : Z in 𝓝 v.val, w.1∈Ioo (0:ℝ) 1 :=
    continuousAt_fst.tendsto (Ioo_mem_nhds hk.1 hk.2)
  have H := ((ch.hasStrictFDerivAt one_ne_zero).comp v.val (lift_regular v.val hk)).congr_of_eventuallyEq
    (show chartH ∘ liftPoint =ᶠ[𝓝 v.val] patchH from domain.mono fun w h => (chart_agrees w h).2.2.1.symm)
  have U := (cu.differentiableAt (by norm_num)).comp v.val (lift_regular v.val hk).differentiableAt
  exact ⟨H.hasFDerivAt.fderiv ▸ H,U.congr_of_eventuallyEq (domain.mono fun w h => (chart_agrees w h).2.2.2)⟩

/-- The actual level coordinate has the determinant quotient as derivative.
Both coordinate derivatives are joint derivatives in (k,p). -/
theorem levelU_implicit_derivative (v : patchSource) :
    let H := fderiv ℝ patchH v.val
    let U := fderiv ℝ patchU v.val
    HasDerivAt (levelU (patchH v.val))
      ((U (1,0)*H (0,1)-U (0,1)*H (1,0))/H (0,1)) v.val.1 := by
  intro H U
  obtain ⟨smooth,du⟩ := patch_joint_regular v
  let k := v.val.1
  let p := v.val.2
  have ht := smooth.hasFDerivAt.comp_hasDerivAt p ((hasDerivAt_const p k).prodMk (hasDerivAt_id' p))
  have hp : H (0,1)≠0 := by
    change fderiv ℝ patchH (k,p) (0,1)≠0
    rw [← show deriv (fun t => patchH (k,t)) p = fderiv ℝ patchH (k,p) (0,1) from ht.deriv]
    exact (patchH_time_positive v).ne'
  have inv : (H.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (H (0,1)) hp),?_⟩
    ext; change 1*H (0,1)=H (0,1); rw [one_mul]
  let g := smooth.implicitFunctionOfProdDomain inv
  have solve := smooth.eventually_apply_implicitFunctionOfProdDomain inv
  have atp : g k=p := (smooth.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv).self_of_nhds.mp rfl
  have dg := (smooth.hasStrictFDerivAt_implicitFunctionOfProdDomain inv).differentiableAt.hasDerivAt
  have curve := (hasDerivAt_id' k).prodMk dg
  have near := (tendsto_id.prodMk_nhds (smooth.tendsto_implicitFunctionOfProdDomain inv)).eventually
    (patchSource_isOpen.mem_nhds v.property)
  have eqU : levelU (patchH v.val) =ᶠ[𝓝 k] (fun x => patchU (x,g x)) := by
    filter_upwards [near,solve] with x hx h
    let w : patchSource := ⟨(x,g x),hx⟩
    have e := (level_at_source w).2.1
    change patchH (x,g x)=patchH v.val at h
    rw [← h]
    simpa [patchH,patchU,w.property.choose,patchProjection,w] using e
  have dU : HasFDerivAt patchU U (k,g k) := by rw [atp]; exact du.hasFDerivAt
  have dH : HasFDerivAt patchH H (k,g k) := by rw [atp]; exact smooth.hasFDerivAt
  have Cu := dU.comp_hasDerivAt k curve
  have Ch := dH.comp_hasDerivAt k curve
  have z : H (1,deriv g k)=0 := by
    have tmp := Ch.congr_of_eventuallyEq (show (fun _ => patchH v.val) =ᶠ[𝓝 k] (fun x => patchH (x,g x)) from Filter.EventuallyEq.symm solve)
    exact tmp.deriv.symm.trans (deriv_const _ _)
  have split (L : (ℝ × ℝ) →L[ℝ] ℝ) (t : ℝ) : L (1,t)=L (1,0)+t*L (0,1) := by
    rw [show ((1,t):ℝ × ℝ)=(1,0)+t • ((0,1):ℝ × ℝ) by ext <;> simp,map_add,map_smul]; rfl
  apply (Cu.congr_of_eventuallyEq eqU).congr_deriv
  change U (1,deriv g k)=_
  rw [split] at z ⊢
  apply (eq_div_iff hp).2
  linear_combination U (0,1)*z

def patchV (w : ℝ × ℝ) := patchU w*patchH w

/-- The order (k,p) gives a positive denominator. Reversing the source
order reverses the determinant sign, as in the manuscript. -/
def projectionDet (w : ℝ × ℝ) :=
  let U := fderiv ℝ patchU w
  let V := fderiv ℝ patchV w
  U (1,0)*V (0,1)-U (0,1)*V (1,0)

theorem levelU_projection_derivative (v : patchSource) :
    let hp := fderiv ℝ patchH v.val (0,1)
    HasDerivAt (levelU (patchH v.val)) (projectionDet v.val/(patchU v.val*hp)) v.val.1 ∧
      0<patchU v.val*hp := by
  intro hp
  obtain ⟨dh,du⟩ := patch_joint_regular v
  have slice := dh.hasFDerivAt.comp_hasDerivAt v.val.2
    ((hasDerivAt_const v.val.2 v.val.1).prodMk (hasDerivAt_id' v.val.2))
  have pos : 0<hp := by
    change 0<fderiv ℝ patchH v.val (0,1)
    rw [← show deriv (fun p => patchH (v.val.1,p)) v.val.2=fderiv ℝ patchH v.val (0,1) from slice.deriv]
    exact patchH_time_positive v
  have u : 0<patchU v.val := by
    rw [patchU,dif_pos v.property.choose]; exact (level_at_source v).2.2
  have V := du.hasFDerivAt.mul dh.hasFDerivAt
  have eq : fderiv ℝ patchV v.val=_ := V.fderiv
  refine ⟨(levelU_implicit_derivative v).congr_deriv ?_,mul_pos u pos⟩
  unfold projectionDet
  rw [eq]
  simp only [add_apply,smul_apply,smul_eq_mul]
  change _ = _ / (patchU v.val*hp)
  dsimp only [hp] at pos ⊢
  field_simp [u.ne',pos.ne']; ring

/-- On the fundamental open patch, a nonzero projection determinant
everywhere implies global injectivity. -/
theorem patch_injective_of_det_ne (nonzero : ∀ v : patchSource, projectionDet v.val≠0) :
    Function.Injective patchProjection := by
  apply patch_injective_of_level_regular
  intro h κ hh hκ eq k mem
  have dom : k∈Ioo (0:ℝ) 1 := ⟨hκ.1.trans mem.1,mem.2⟩
  obtain ⟨p,⟨hp,ph⟩,_⟩ := (open_slope_fiber hh hκ eq dom).2 mem.1
  let v : patchSource := ⟨(k,p),dom,hp⟩
  have sh : patchH v.val=h := by simpa only [v,patchH,dif_pos dom] using ph
  obtain ⟨d,pos⟩ := levelU_projection_derivative v
  rw [← sh,d.deriv]
  exact div_ne_zero (nonzero v) pos.ne'

open Real

/-- Squared sine of the midpoint phase and the signed third target
coordinate on the fundamental patch. -/
def patchR (v : ℝ × ℝ) :=
  if hk : v.1∈Ioo (0:ℝ) 1 then ((full v.1 hk.1 hk.2).leftBracket 0).r v.2 else 0

def patchW (v : ℝ × ℝ) :=
  if hk : v.1∈Ioo (0:ℝ) 1 then
    let J := full v.1 hk.1 hk.2
    (-v.1)*J.s v.2*sqrt (1-patchR v)/J.d v.2
  else 0

private def chartR (x : Lift) := chartZ x/chartD x
private def chartW (x : Lift) := -x.1.1*sin x.2.1*sqrt (1-chartR x)/speed x.1.1 x.2.1

theorem patch_chart_strict (v : patchSource) :
    HasStrictFDerivAt patchU (fderiv ℝ patchU v.val) v.val ∧
    HasStrictFDerivAt patchR (fderiv ℝ patchR v.val) v.val ∧ ContinuousAt patchW v.val := by
  let k := v.val.1
  let p := v.val.2
  have hk := v.property.choose
  let J := full k hk.1 hk.2
  let B := J.leftBracket 0
  have hp : p∈Ioo J.p0 J.p1 := v.property.choose_spec
  let x := liftPoint v.val
  have agree := chart_agrees v.val hk
  have HA := localAmplitude_eq v.val hk
  have qq : x.1.2-x.2.2≠0 := by
    change p-secondIntegral k (localAmplitude v.val)≠0
    rw [HA]; exact (B.q_pos p (Ioo_subset_Icc_self hp)).ne'
  have ee : x.2.2≠0 := by
    change secondIntegral k (localAmplitude v.val)≠0
    rw [HA]; exact (J.toJacobiInit.eps_pos (J.p0_pos.trans hp.1)).ne'
  have rad : 0<1-x.1.1^2 := by change 0<1-k^2; have : 0<k := hk.1; have : k<1 := hk.2; nlinarith
  have sp := radicand_pos x.1.1 hk.1 hk.2 x.2.1
  have ca : ContDiffAt ℝ 1 chartA x := by unfold chartA speed; fun_prop (disch := first | exact sp.ne' | exact qq)
  have cb : ContDiffAt ℝ 1 chartB x := by unfold chartB speed; fun_prop (disch := first | exact sp.ne' | exact ee)
  have cz : ContDiffAt ℝ 1 chartZ x := ca.mul cb
  have cd : ContDiffAt ℝ 1 chartD x := by unfold chartD; fun_prop
  have dp : 0<chartD x := agree.2.1 ▸ B.Dz_pos' hp
  have cr : ContDiffAt ℝ 1 chartR x := cz.div cd dp.ne'
  have req (w : Z) (h : w.1∈Ioo (0:ℝ) 1) : chartR (liftPoint w)=patchR w := by
    rw [chartR,(chart_agrees w h).1,(chart_agrees w h).2.1,patchR,dif_pos h]; rfl
  have rr : chartR x=B.r p := req v.val hk |>.trans (dif_pos hk)
  have rp : 0<1-x.1.1^2*(chartZ x/chartD x) := by
    change 0<1-k^2*chartR x; rw [rr]; change 0<1-B.k^2*B.r p
    rw [B.one_sub_k2_r hp]; exact div_pos rad (B.Dz_pos' hp)
  have cu : ContDiffAt ℝ 1 chartU x := by
    unfold chartU speed
    fun_prop (disch := first | exact rp.ne' | exact dp.ne' | exact sp.ne' | exact (Real.sqrt_pos.mpr sp).ne')
  have cw : ContinuousAt chartW x := by
    have := cr.continuousAt; unfold chartW speed
    fun_prop (disch := exact (Real.sqrt_pos.mpr sp).ne')
  have domain : ∀ᶠ w : Z in 𝓝 v.val, w.1∈Ioo (0:ℝ) 1 := continuousAt_fst.tendsto (Ioo_mem_nhds hk.1 hk.2)
  have li := lift_regular v.val hk
  have U := ((cu.hasStrictFDerivAt one_ne_zero).comp v.val li).congr_of_eventuallyEq
    (show chartU ∘ liftPoint =ᶠ[𝓝 v.val] patchU from domain.mono fun w h => (chart_agrees w h).2.2.2.symm)
  have R := ((cr.hasStrictFDerivAt one_ne_zero).comp v.val li).congr_of_eventuallyEq
    (show chartR ∘ liftPoint =ᶠ[𝓝 v.val] patchR from domain.mono req)
  refine ⟨U.hasFDerivAt.fderiv ▸ U,R.hasFDerivAt.fderiv ▸ R,?_⟩
  apply (ContinuousAt.comp (g := chartW) (f := liftPoint) cw li.continuousAt).congr_of_eventuallyEq
  filter_upwards [domain] with w h
  rw [Function.comp_apply,chartW,req w h,patchW,dif_pos h]
  change _ = -w.1*sin (localAmplitude w)*sqrt (1-patchR w)/speed w.1 (localAmplitude w)
  rw [localAmplitude_eq w h]; rfl

end JacobiConcrete
