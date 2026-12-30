import SE2Conjugate.ProjectionInjectivity

noncomputable section
namespace JacobiConcrete
open Topology Set Filter
open scoped Topology
private abbrev Z := ℝ × ℝ

instance : TopologicalSpace patchSource := by unfold patchSource; infer_instance

private theorem range_of_det {L : Z →L[ℝ] Z}
    (nd : (L (1,0)).1*(L (0,1)).2-(L (0,1)).1*(L (1,0)).2≠0) : L.range=⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro y
  let a := (L (1,0)).1
  let b := (L (0,1)).1
  let c := (L (1,0)).2
  let d := (L (0,1)).2
  let det := a*d-b*c
  have n : det≠0 := nd
  let v := (d*y.1-b*y.2)/det
  let w := (a*y.2-c*y.1)/det
  refine ⟨v • ((1,0):Z)+w • ((0,1):Z),?_⟩
  change L (v • ((1,0):Z)+w • ((0,1):Z))=y
  rw [map_add,map_smul,map_smul]
  apply Prod.ext
  · change v*a+w*b=y.1; dsimp only [v,w]; field_simp [n]; dsimp [det]; ring
  · change v*c+w*d=y.2; dsimp only [v,w]; field_simp [n]; dsimp [det]; ring



private theorem open_patch_map {f : Z → Z}
    (inj : Function.Injective (fun v : patchSource => f v.val))
    (reg : ∀ v : patchSource, ∃ L : Z →L[ℝ] Z,
      HasStrictFDerivAt f L v.val ∧ L.range=⊤) :
    IsOpenEmbedding (fun v : patchSource => f v.val) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ inj ?_
  · apply continuous_iff_continuousAt.mpr; intro v
    obtain ⟨L,h,_⟩ := reg v
    exact h.continuousAt.comp continuousAt_subtype_val
  · apply isOpenMap_iff_nhds_le.mpr; intro v
    obtain ⟨L,h,surj⟩ := reg v
    change 𝓝 (f v.val) ≤ Filter.map (f ∘ Subtype.val) (𝓝 v)
    have eq : Filter.map (fun a : patchSource => a.val) (𝓝 v) = 𝓝 v.val :=
      patchSource_isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq v
    exact le_of_eq ((h.map_nhds_eq_of_surj surj).symm.trans
      ((congrArg (Filter.map f) eq.symm).trans Filter.map_map))

private theorem pair_eq (v : patchSource) : (patchU v.val,patchV v.val)=patchProjection v := by
  have hk := v.property.choose
  simp only [patchV,patchU,patchH,dif_pos hk,patchProjection]
  rfl

theorem fundamental_projection_openEmbedding : IsOpenEmbedding patchProjection := by
  rw [show patchProjection=(fun v : patchSource => (patchU v.val,patchV v.val)) from funext (fun v => (pair_eq v).symm)]
  apply open_patch_map (f := fun z => (patchU z,patchV z))
  · intro x y e; apply fundamental_patch_injective; rw [← pair_eq,← pair_eq]; exact e
  intro v
  have u := (patch_chart_strict v).1
  have h := (patch_joint_regular v).1
  have vv := u.mul h
  refine ⟨_,u.prodMk vv,range_of_det ?_⟩
  have d := patch_projection_nonsingular v
  unfold projectionDet at d
  rw [show fderiv ℝ patchV v.val=_ from vv.hasFDerivAt.fderiv] at d
  exact d

private def coord (v : patchSource) : Z := (patchR v.val,v.val.1)

private theorem coord_eq (v : patchSource) : patchR v.val=
    ((full v.val.1 v.property.choose.1 v.property.choose.2).leftBracket 0).r v.val.2 := dif_pos v.property.choose

private theorem coord_inj : Function.Injective coord := by
  intro x y eq
  have kx := congrArg Prod.snd eq
  have r := congrArg Prod.fst eq
  change x.val.1=y.val.1 at kx
  change patchR x.val=patchR y.val at r
  let J := full x.val.1 x.property.choose.1 x.property.choose.2
  let L := full y.val.1 y.property.choose.1 y.property.choose.2
  have jl : J=L := by dsimp [J,L]; congr 1
  rw [coord_eq,coord_eq] at r
  change (J.leftBracket 0).r x.val.2=(L.leftBracket 0).r y.val.2 at r
  rw [← jl] at r
  have yp : y.val.2∈Ioo J.p0 J.p1 := jl ▸ y.property.choose_spec
  let xx : Icc J.p0 J.p1 := ⟨x.val.2,Ioo_subset_Icc_self x.property.choose_spec⟩
  let yy : Icc J.p0 J.p1 := ⟨y.val.2,Ioo_subset_Icc_self yp⟩
  have same : J.patchCoordinate xx=J.patchCoordinate yy := Subtype.ext r
  exact Subtype.ext (Prod.ext kx (congrArg Subtype.val (J.patchCoordinate.injective same)))

private theorem coord_open : IsOpenEmbedding coord := by
  apply open_patch_map (f := fun z => (patchR z,z.1)) coord_inj
  intro v
  have r := (patch_chart_strict v).2.1
  have fst := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := v.val)
  refine ⟨_,r.prodMk fst,range_of_det ?_⟩
  let k := v.val.1
  let p := v.val.2
  let J := full k v.property.choose.1 v.property.choose.2
  let B := J.leftBracket 0
  have hp : p∈Ioo B.p0 B.p1 := v.property.choose_spec
  have e := r.hasFDerivAt.comp_hasDerivAt p ((hasDerivAt_const p k).prodMk (hasDerivAt_id' p))
  have eq : (fun t => patchR (k,t))=B.r := funext (fun _ => dif_pos v.property.choose)
  have hder : deriv (fun t => patchR (k,t)) p=fderiv ℝ patchR v.val (0,1) := e.deriv
  rw [eq,(B.hasDerivAt_r hp).deriv] at hder
  have z : 0<B.zp p := by simpa [B,JacobiFull.leftBracket] using B.ε_zp_pos hp
  have kk : 0<1-B.k^2 := by nlinarith [B.k_pos,B.k_lt_one]
  change _ * 0 - (fderiv ℝ patchR v.val (0,1))*1≠0
  rw [← hder,mul_zero,zero_sub,mul_one,neg_ne_zero]
  exact (div_pos (mul_pos kk z) (sq_pos_of_pos (B.Dz_pos' hp))).ne'

/-- The order of the source coordinates is (z,k), as in the manuscript. -/
abbrev OpenAtlas := Ioo (0:ℝ) 1 × Ioo (0:ℝ) 1

def atlasSourcePoint (w : OpenAtlas) : patchSource := by
  let k := w.2
  let J := full k k.2.1 k.2.2
  let z := w.1
  let p := J.patchTime z
  have spec := J.patch_time_spec (Ioo_subset_Icc_self z.2)
  have rp : (J.leftBracket 0).r J.p0=0 := by
    let B := J.leftBracket 0
    exact B.r_of_z_zero (by change B.toJacobiData.z B.p0=0; rw [B.z_p0,show B.ε=1 from rfl]; norm_num)
  have rq : (J.leftBracket 0).r J.p1=1 := by
    let B := J.leftBracket 0
    exact B.r_of_z_one (by change B.toJacobiData.z B.p1=1; rw [B.z_p1,show B.ε=1 from rfl]; norm_num)
  refine ⟨(k,p),k.2,⟨spec.1.1.lt_of_ne (fun eq => ?_),spec.1.2.lt_of_ne (fun eq => ?_)⟩⟩
  · exact z.2.1.ne (rp.symm.trans ((congrArg (J.leftBracket 0).r eq).trans spec.2))
  · exact z.2.2.ne (spec.2.symm.trans ((congrArg (J.leftBracket 0).r eq).trans rq))

private theorem atlas_coords (w : OpenAtlas) : coord (atlasSourcePoint w)=(w.1.val,w.2.val) := by
  let J := full w.2.val w.2.2.1 w.2.2.2
  refine Prod.ext ?_ rfl
  change patchR (w.2.val,J.patchTime w.1)=w.1.val
  rw [patchR,dif_pos w.2.2]
  exact (J.patch_time_spec (Ioo_subset_Icc_self w.1.2)).2

theorem atlas_source_embedding : IsEmbedding atlasSourcePoint := by
  have q : coord ∘ atlasSourcePoint=Prod.map Subtype.val Subtype.val := funext atlas_coords
  have emb : IsEmbedding (coord ∘ atlasSourcePoint) := q ▸ IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  exact (coord_open.isEmbedding.of_comp_iff).mp emb

/-- Each of the sign changes in the manuscript is a coordinate reflection.
The signs of U, V and W may be chosen independently. -/
def signedAtlas (u v w : ℝ) (z : OpenAtlas) : (ℝ × ℝ) × ℝ :=
  let p := atlasSourcePoint z
  ((u*(patchProjection p).1,v*(patchProjection p).2),w*patchW p.val)

theorem signed_atlas_embedding {u v : ℝ} (hu : u≠0) (hv : v≠0) (w : ℝ) :
    Function.Injective (fun z => (signedAtlas u v w z).1) ∧ IsEmbedding (signedAtlas u v w) := by
  let F := patchProjection ∘ atlasSourcePoint
  have fp : IsEmbedding F := fundamental_projection_openEmbedding.isEmbedding.comp atlas_source_embedding
  have refl : IsEmbedding (fun x : Z => (u*x.1,v*x.2)) := by
    apply IsEmbedding.of_leftInverse (f := fun y : Z => (y.1/u,y.2/v)) (g := fun x : Z => (u*x.1,v*x.2)) _ (by fun_prop) (by fun_prop)
    intro x; ext <;> simp [hu,hv]
  have proj := refl.comp fp
  have W : Continuous (fun z : OpenAtlas => w*patchW (atlasSourcePoint z).val) := by
    apply continuous_const.mul
    apply continuous_iff_continuousAt.mpr
    intro z
    have cv : Continuous (fun z : OpenAtlas => (atlasSourcePoint z).val) :=
      (continuous_subtype_val : Continuous (fun v : patchSource => v.val)).comp atlas_source_embedding.continuous
    exact (ContinuousAt.comp (g := patchW) (f := fun z : OpenAtlas => (atlasSourcePoint z).val)
      (patch_chart_strict (atlasSourcePoint z)).2.2 cv.continuousAt)
  exact ⟨proj.injective,IsEmbedding.of_comp (proj.continuous.prodMk W) continuous_fst proj⟩

end JacobiConcrete
