import SE2Conjugate.HalfAngleAtlas
import SE2Conjugate.ProjectionRestriction

noncomputable section
namespace JacobiConcrete
open Set Real Filter SE2Caustic.Projection
open scoped Topology

/-- A total extension lets us take ordinary derivatives on the open rectangle. -/
private def interiorCoordinate (v : ℝ) : Ioo (0:ℝ) 1 :=
  if h : v ∈ Ioo (0:ℝ) 1 then ⟨v,h⟩ else ⟨1/2,by constructor <;> norm_num⟩

private theorem interior_continuous {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    ContinuousAt interiorCoordinate v := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  apply continuousAt_id.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hv] with x hx
  simp [interiorCoordinate,hx]

def interiorAtlas (q : Plane) : OpenAtlas := (interiorCoordinate q.1,interiorCoordinate q.2)
def rectSource (q : Plane) : Plane := (atlasSourcePoint (interiorAtlas q)).val

private theorem split_map (f : Plane →L[ℝ] ℝ) (q : Plane) :
    f q = q.1*f (1,0) + q.2*f (0,1) := by
  conv_lhs => rw [show q = q.1 • ((1,0):Plane) + q.2 • ((0,1):Plane) by ext <;> simp,map_add,map_smul,map_smul]
  rfl

theorem atlas_coordinate_derivative (w : OpenAtlas) :
    let q : Plane := (w.1.val,w.2.val)
    let v := atlasSourcePoint w
    let r := fderiv ℝ patchR v.val
    let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
    let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
    let inverseRate := snd.prod ((r (0,1))⁻¹ • (fst - r (1,0) • snd))
    0 < r (0,1) ∧ HasFDerivAt rectSource inverseRate q := by
  intro q v r fst snd inverseRate
  have atw : interiorAtlas q = w := by ext <;> simp [interiorAtlas,interiorCoordinate,q,w.1.2,w.2.2]
  have atq : rectSource q=v.val := congrArg (fun x => (atlasSourcePoint x).val) atw
  have cont : ContinuousAt rectSource q := by
    have I : ContinuousAt interiorAtlas q := (interior_continuous w.1.2 |>.comp (f:=Prod.fst) (x:=q) continuousAt_fst).prodMk
      (interior_continuous w.2.2 |>.comp (f:=Prod.snd) (x:=q) continuousAt_snd)
    exact (continuous_subtype_val.comp atlas_source_embedding.continuous).continuousAt.comp I
  let k := v.val.1
  let p := v.val.2
  let hk := v.property.choose
  let J := full k hk.1 hk.2
  let C := J.leftBracket 0
  have hp : p∈Ioo C.p0 C.p1 := v.property.choose_spec
  have R := (patch_chart_strict v).2.1.hasFDerivAt
  have sl := R.comp_hasDerivAt p ((hasDerivAt_const p k).prodMk (hasDerivAt_id' p))
  have same : (fun t => patchR (k,t))=C.r := funext (fun _ => dif_pos hk)
  have col : r (0,1)=deriv C.r p := by rw [← same]; exact sl.deriv.symm
  have dpos : 0 < r (0,1) := by
    rw [col,(C.hasDerivAt_r hp).deriv]
    have dz : 0<C.zp p := by simpa [C,JacobiFull.leftBracket] using C.ε_zp_pos hp
    exact div_pos (mul_pos (by nlinarith [C.k_pos,C.k_lt_one]) dz) (sq_pos_of_pos (C.Dz_pos' hp))
  refine ⟨dpos,?_⟩
  let coord := fun x : Plane => (patchR x,x.1)
  have near : coord ∘ rectSource =ᶠ[𝓝 q] id := by
    filter_upwards [continuousAt_fst (isOpen_Ioo.mem_nhds w.1.2),
      continuousAt_snd (isOpen_Ioo.mem_nhds w.2.2)] with y hy hk'
    change y.1 ∈ Ioo (0:ℝ) 1 at hy
    change y.2 ∈ Ioo (0:ℝ) 1 at hk'
    let W := interiorAtlas y
    have wi : W=(⟨y.1,hy⟩,⟨y.2,hk'⟩) := by dsimp only [W,interiorAtlas,interiorCoordinate]; rw [dif_pos hy,dif_pos hk']
    change (patchR (atlasSourcePoint W).val,(atlasSourcePoint W).val.1)=y
    rw [wi]
    refine Prod.ext ?_ rfl
    change patchR (y.2,(full y.2 hk'.1 hk'.2).patchTime y.1)=y.1
    simp only [patchR, dif_pos hk']
    exact ((full y.2 hk'.1 hk'.2).patch_time_spec (Ioo_subset_Icc_self hy)).2
  have fc : HasFDerivAt coord (r.prod fst) (rectSource q) := by
    rw [atq]; exact R.prodMk (hasFDerivAt_fst (p:=v.val))
  have left : Function.LeftInverse inverseRate (r.prod fst) := by
    intro x
    refine Prod.ext rfl ?_
    change (r (0,1))⁻¹ * (r x-r (1,0)*x.1)=x.2
    rw [split_map r x]
    field_simp [dpos.ne']
    ring
  exact HasFDerivAt.of_comp_of_leftInverse cont fc (hasFDerivAt_id q) near left

theorem atlas_amplitude_rate (w : OpenAtlas) :
    let k := w.2.val
    let J := full k w.2.2.1 w.2.2.2
    let p := (atlasSourcePoint w).val.2
    let R := fderiv ℝ patchR (k,p) (0,1)
    HasDerivAt (fun z => amplitude k w.2.2.1 w.2.2.2 (rectSource (z,k)).2)
      (J.d p / R) w.1.val ∧ 0 < J.d p / R := by
  intro k J p R
  obtain ⟨pos,der⟩ := atlas_coordinate_derivative w
  have slice := der.comp_hasDerivAt w.1.val ((hasDerivAt_id' w.1.val).prodMk (hasDerivAt_const w.1.val k))
  have Wi : interiorAtlas (w.1.val,k)=w := by ext <;> simp [k,interiorAtlas,interiorCoordinate,w.1.2,w.2.2]
  have atp : (rectSource (w.1.val,k)).2=p := congrArg (fun y => (atlasSourcePoint y).val.2) Wi
  have time : HasDerivAt (fun z => (rectSource (z,k)).2) R⁻¹ w.1.val := by
    dsimp only [R]
    rw [show (k,p)=(atlasSourcePoint w).val from rfl]
    simpa [Function.comp_def] using (hasFDerivAt_snd (𝕜 := ℝ) (p := rectSource (w.1.val,k))).comp_hasDerivAt w.1.val slice
  have amp := hasDerivAt_amplitude k w.2.2.1 w.2.2.2 ((rectSource (w.1.val,k)).2)
  refine ⟨(amp.comp w.1.val time).congr_deriv ?_, div_pos (J.d_pos p) pos⟩
  rw [atp,div_eq_mul_inv]
  rfl

/-- Oriented area of the actual signed atlas in the manuscript order (z,k). -/
def signedAtlasArea (w : OpenAtlas) (u v c : ℝ) :=
  let q : Plane := (w.1.val,w.2.val)
  area (fderiv ℝ (fun y => (signedAtlas u v c (interiorAtlas y)).1.1) q)
    (fderiv ℝ (fun y => (signedAtlas u v c (interiorAtlas y)).1.2) q)

theorem signed_atlas_area_formula (w : OpenAtlas) (u v c : ℝ) :
    let p := (atlasSourcePoint w).val
    signedAtlasArea w u v c = -(u*v)*projectionDet p / (fderiv ℝ patchR p (0,1)) := by
  intro p
  let q : Plane := (w.1.val,w.2.val)
  let s := atlasSourcePoint w
  let r := fderiv ℝ patchR p
  let U := fderiv ℝ patchU p
  let V := fderiv ℝ patchV p
  let T := fderiv ℝ rectSource q
  obtain ⟨pos,der⟩ := atlas_coordinate_derivative w
  have inv := der.fderiv
  have atw : rectSource q=p := by
    have wi : interiorAtlas q=w := by ext <;> simp [interiorAtlas,interiorCoordinate,q,w.1.2,w.2.2]
    exact congrArg (fun y => (atlasSourcePoint y).val) wi
  have du : HasFDerivAt patchU U (rectSource q) := by rw [atw]; exact (patch_chart_strict s).1.hasFDerivAt
  have dv : HasFDerivAt patchV V (rectSource q) := by
    rw [atw]
    exact ((patch_chart_strict s).1.hasFDerivAt.mul (patch_joint_regular s).1.hasFDerivAt).differentiableAt.hasFDerivAt
  have de : HasFDerivAt rectSource T q := der.differentiableAt.hasFDerivAt
  have pair (y : Plane) :
      (patchU (rectSource y),patchV (rectSource y))=patchProjection (atlasSourcePoint (interiorAtlas y)) := by
    let pt := atlasSourcePoint (interiorAtlas y)
    change (patchU pt.val,patchV pt.val) = patchProjection pt
    simp only [patchV,patchU,patchH,patchProjection,dif_pos pt.property.choose]
    rfl
  have eqU : (fun y => (signedAtlas u v c (interiorAtlas y)).1.1) =
      fun y => u * patchU (rectSource y) := funext fun y => congrArg (fun a : Plane => u*a.1) (pair y).symm
  have eqV : (fun y => (signedAtlas u v c (interiorAtlas y)).1.2) =
      fun y => v * patchV (rectSource y) := funext fun y => congrArg (fun a : Plane => v*a.2) (pair y).symm
  have col1 : T (1,0)=(0,(r (0,1))⁻¹) := by
    dsimp only [T]; rw [inv]; ext <;> simp [r,p]
  have col2 : T (0,1)=(1,-(r (1,0))*(r (0,1))⁻¹) := by
    dsimp only [T]; rw [inv]; ext <;> simp [r,p,mul_comm]
  unfold signedAtlasArea
  rw [eqU,eqV]
  have dU := ((du.comp q de).const_smul u).fderiv
  have dV := ((dv.comp q de).const_smul v).fderiv
  change area (fderiv ℝ (fun y => u • (patchU ∘ rectSource) y) q)
    (fderiv ℝ (fun y => v • (patchV ∘ rectSource) y) q) = _
  change area (fderiv ℝ (u • (patchU ∘ rectSource)) q) (fderiv ℝ (v • (patchV ∘ rectSource)) q) = _
  rw [dU,dV]
  unfold area
  change (u*U (T (1,0)))*(v*V (T (0,1))) - (u*U (T (0,1)))*(v*V (T (1,0))) =
      -(u*v)*(U (1,0)*V (0,1)-U (0,1)*V (1,0))/r (0,1)
  rw [col1,col2,split_map U (0,(r (0,1))⁻¹),split_map V (1,-(r (1,0))*(r (0,1))⁻¹),
      split_map U (1,-(r (1,0))*(r (0,1))⁻¹),split_map V (0,(r (0,1))⁻¹)]
  simp only [zero_mul,one_mul,zero_add]
  ring

theorem fundamental_atlas_orientation (w : OpenAtlas) : signedAtlasArea w 1 1 1 < 0 := by
  rw [signed_atlas_area_formula]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (patch_projection_positive _))
    (atlas_coordinate_derivative w).1

theorem every_signed_patch_regular (w : OpenAtlas) {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (c : ℝ) :
    signedAtlasArea w u v c ≠ 0 := by
  rw [signed_atlas_area_formula]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hu hv)) (patch_projection_positive _).ne')
    (atlas_coordinate_derivative w).1.ne'

/-- Each physical endpoint is represented by a regular signed chart. -/
theorem physical_signed_patch_regular (w : OpenAtlas) (σ τ : ℝ) (nonzero : σ ≠ 0) :
    let v := atlasSourcePoint w
    let J := core v.val.1 v.property.choose.1 v.property.choose.2
    J.toJacobiFull.J2 τ v.val.2 = 0 →
      J.halfAngleTarget σ (τ-v.val.2) (2*v.val.1*v.val.2) =
        signedAtlas σ (σ*phaseSign (J.s τ)) (phaseSign (J.c τ)) w ∧
      signedAtlasArea w σ (σ*phaseSign (J.s τ)) (phaseSign (J.c τ)) ≠ 0 := by
  intro v J root
  have sign : phaseSign (J.s τ) ≠ 0 := by unfold phaseSign; split <;> norm_num
  exact ⟨signed_endpoint_eq w σ τ root, every_signed_patch_regular w nonzero (mul_ne_zero nonzero sign) _⟩

end JacobiConcrete
