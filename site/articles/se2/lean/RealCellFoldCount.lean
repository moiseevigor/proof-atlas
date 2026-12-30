import SE2Conjugate.RealCellProper
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

/-- All solutions just above the minimum lie in any prescribed neighborhood
of the optimizer. This turns the local fold count into a full fiber count. -/
theorem critical_fibers_concentrate {n v : ℝ} (hn : 1≤n) (hv : 0<v) {O : Set (ℝ×ℝ)}
    (near : O∈𝓝 (criticalPointAt v n)) :
    ∀ᶠ u in 𝓝[>] (criticalValue v n), physicalFiber n u v ⊆ O := by
  let m := criticalValue v n
  let p := criticalPointAt v n
  obtain ⟨hit,minimum⟩ := fixed_target_global_minimum hn hv
  have drift : 0<K p.1-Floquet.E p.1 := sub_pos.mpr (by simpa only [full_K,full_E] using (full p.1 hit.1.1 hit.1.2).E_lt_K)
  have qpos := (mul_pos (by linarith : 0<2*n-1) drift).trans_le (real_cell_drift_floor hit.1 n hit.2.1.1)
  have mpos : 0<m := div_pos (mul_pos (sqrt_pos.mpr (show 0<1-p.1^2 by nlinarith [hit.1.1,hit.1.2])) qpos) (speed_pos _ hit.1.1 hit.1.2 _)
  let S := fun e : Ioi (0:ℝ) => {z ∈ physicalLevel n v | cellU n z.1 z.2≤m+e.1}
  have compact (e) : IsCompact (S e) := fixed_target_compact_sublevel hv (add_nonneg mpos.le e.2.le) hn
  have directed : Directed (· ⊇ ·) S := by
    intro i j
    refine ⟨⟨min i.1 j.1,show (0:ℝ)<min i.1 j.1 from lt_min i.2 j.2⟩,fun z hz => ⟨hz.1,hz.2.trans ?_⟩,fun z hz => ⟨hz.1,hz.2.trans ?_⟩⟩
    · exact add_le_add_right (min_le_left ..) m
    · exact add_le_add_right (min_le_right ..) m
  have : Nonempty (Ioi (0:ℝ)) := ⟨⟨1,show (0:ℝ)<1 by norm_num⟩⟩
  obtain ⟨e,sub⟩ := exists_subset_nhds_of_isCompact' directed compact (fun e => (compact e).isClosed) (U:=O) (by
    intro z hz
    have H := mem_iInter.mp hz
    have hz' := (H (⟨1,show (0:ℝ)<1 by norm_num⟩ : Ioi (0:ℝ))).1
    have le : cellU n z.1 z.2≤m := by
      by_contra! h
      have := (H ⟨(cellU n z.1 z.2-m)/2,show 0<(cellU n z.1 z.2-m)/2 by linarith⟩).2
      change cellU n z.1 z.2≤m+(cellU n z.1 z.2-m)/2 at this;linarith
    rwa [(minimum z hz').2.mp (le.antisymm (minimum z hz').1)])
  filter_upwards [Ioo_mem_nhdsGT (show m<m+e.1 from lt_add_of_pos_right _ e.2)] with u hu
  rintro z ⟨hz,eq⟩
  exact sub ⟨hz,eq.le.trans hu.2.le⟩

private theorem local_fold_intervals {f : ℝ → ℝ} {k : ℝ}
    (ct : ContinuousAt f k) (zero : deriv f k=0) (pos : 0<deriv (deriv f) k)
    {G : Set ℝ} (good : G∈𝓝 k) :
    ∃ l r : ℝ, l<k ∧ k<r ∧ Icc l r⊆G ∧ ContinuousOn f (Icc l r) ∧
      StrictAntiOn f (Icc l k) ∧ StrictMonoOn f (Icc k r) := by
  have sameSign := eventually_nhdsWithin_sign_eq_of_deriv_pos pos zero
  obtain ⟨l,r,_,inter,sub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem good sameSign)
  obtain ⟨lk,kr⟩ := Icc_mem_nhds_iff.mp inter
  have neg {x} (hx : x∈Icc l r) (h : x<k) : deriv f x<0 := by
    have E := (sub hx).2
    exact sign_eq_neg_one_iff.mp ((show SignType.sign (deriv f x)=SignType.sign (x-k) from E).trans (sign_neg (sub_neg.mpr h)))
  have plus {x} (hx : x∈Icc l r) (h : k<x) : 0<deriv f x := by
    have E := (sub hx).2
    exact sign_eq_one_iff.mp ((show SignType.sign (deriv f x)=SignType.sign (x-k) from E).trans (sign_pos (sub_pos.mpr h)))
  have cont : ContinuousOn f (Icc l r) := by
    intro x hx
    rcases lt_trichotomy x k with h|rfl|h
    · exact (differentiableAt_of_deriv_ne_zero (neg hx h).ne).continuousAt.continuousWithinAt
    · exact ct.continuousWithinAt
    · exact (differentiableAt_of_deriv_ne_zero (plus hx h).ne').continuousAt.continuousWithinAt
  have left : Icc l k⊆Icc l r := Icc_subset_Icc_right kr.le
  have right : Icc k r⊆Icc l r := Icc_subset_Icc_left lk.le
  refine ⟨l,r,lk,kr,fun x hx => (sub hx).1,cont,strictAntiOn_of_deriv_neg (convex_Icc ..) (cont.mono left) ?_,
    strictMonoOn_of_deriv_pos (convex_Icc ..) (cont.mono right) ?_⟩
  · intro x hx; rw [interior_Icc] at hx; exact neg (left (Ioo_subset_Icc_self hx)) hx.2
  · intro x hx; rw [interior_Icc] at hx; exact plus (right (Ioo_subset_Icc_self hx)) hx.1

/-- For every positive target and every real cell label, all sufficiently
nearby values strictly above the threshold have exactly two entire physical
sources, one on each side of the critical modulus. -/
theorem zero_count_near_threshold {n v : ℝ} (hn : 1≤n) (hv : 0<v) :
    ∀ᶠ u in 𝓝[>] (criticalValue v n),
      ∃ x y : ℝ×ℝ, x.1<criticalModulusAt v n ∧ criticalModulusAt v n<y.1 ∧
        physicalFiber n u v={x,y} := by
  let p := criticalPointAt v n
  let k := criticalModulusAt v n
  let m := criticalValue v n
  obtain ⟨hit,_⟩ := fixed_target_global_minimum hn hv
  have hk : k∈Ioo 0 1 := hit.1
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec hk hn
  obtain ⟨a,center,smooth,level,graph⟩ := critical_level_graph hk hn
  let f := fun x => cellU n x (a x)
  have atK : f k=m := by dsimp [f,m,criticalValue,criticalPointAt];rw [show criticalModulusAt v n=k from rfl,center]
  obtain ⟨stat,curv,pos,_⟩ := critical_level_curvature hk hn center smooth level
  have va := (real_cell_root_v_rate hk hn (Ioo_subset_Icc_self strip) positive zero).2.2
  rw [←center] at va
  have rate := fixed_target_u_rate hk (smooth.differentiableAt (by decide)) _ level va.ne'
  have amplitude : ∀ᶠ x in 𝓝 k, a x∈Ioo (-(π/2)) π := smooth.continuousAt.tendsto (isOpen_Ioo.mem_nhds (center.symm ▸ strip))
  have physical : ∀ᶠ x in 𝓝 k, (x,a x)∈physicalLevel n v := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2,amplitude,level] with x hx hA val
    exact ⟨hx,Ioo_subset_Icc_self hA,val.trans hit.2.2⟩
  obtain ⟨l,r,lk,kr,ok,cont,dec,inc⟩ := local_fold_intervals (f:=f) rate.continuousAt stat (curv.deriv.symm ▸ pos) physical
  let O := {z : ℝ×ℝ | z.1∈Ioo l r ∧ (cellV n z.1 z.2=criticalTarget n k ↔ a z.1=z.2)}
  have nb : O∈𝓝 p := inter_mem (continuousAt_fst.tendsto (Ioo_mem_nhds lk kr)) graph
  have contain := critical_fibers_concentrate hn hv nb
  have nearL : m<f l := atK ▸ dec (left_mem_Icc.mpr lk.le) (right_mem_Icc.mpr lk.le) lk
  have nearR : m<f r := atK ▸ inc (left_mem_Icc.mpr kr.le) (right_mem_Icc.mpr kr.le) kr
  filter_upwards [contain,Ioo_mem_nhdsGT (lt_min nearL nearR)] with u all hu
  have left : Icc l k ⊆ Icc l r := Icc_subset_Icc_right kr.le
  have right : Icc k r ⊆ Icc l r := Icc_subset_Icc_left lk.le
  obtain ⟨x,hx,ux⟩ := intermediate_value_Icc' lk.le (cont.mono left)
    (show u∈Icc (f k) (f l) from ⟨atK.symm ▸ hu.1.le,hu.2.le.trans (min_le_left ..)⟩)
  obtain ⟨y,hy,uy⟩ := intermediate_value_Icc kr.le (cont.mono right)
    (show u∈Icc (f k) (f r) from ⟨atK.symm ▸ hu.1.le,hu.2.le.trans (min_le_right ..)⟩)
  have xk : x<k := lt_of_le_of_ne hx.2 (fun eq => hu.1.ne (atK.symm.trans (eq ▸ ux)))
  have ky : k<y := lt_of_le_of_ne hy.1 (fun eq => hu.1.ne (atK.symm.trans (eq.symm ▸ uy)))
  refine ⟨(x,a x),(y,a y),xk,ky,?_⟩
  ext z;constructor
  · intro hz
    obtain ⟨hmod,repr⟩ := all hz
    have eq := repr.mp (hz.1.2.2.trans hit.2.2.symm)
    have val : f z.1=u := by change cellU n z.1 (a z.1)=u;rw [eq];exact hz.2
    rcases le_total z.1 k with h|h
    · have xx := dec.injOn (show z.1∈Icc l k from ⟨hmod.1.le,h⟩) hx (val.trans ux.symm)
      exact Or.inl (Prod.ext xx (eq.symm.trans (congrArg a xx)))
    · have yy := inc.injOn (show z.1∈Icc k r from ⟨h,hmod.2.le⟩) hy (val.trans uy.symm)
      exact Or.inr (Prod.ext yy (eq.symm.trans (congrArg a yy)))
  · rintro (rfl|rfl)
    · exact ⟨ok (left hx),ux⟩
    · exact ⟨ok (right hy),uy⟩

theorem cellEndpoint_contDiffAt (n : ℝ) {p : ℝ×ℝ} (hk : p.1∈Ioo 0 1) :
    ContDiffAt ℝ 1 (cellEndpoint n) p := by
  obtain ⟨f,e⟩ := AnalyticElliptic.incomplete_analytic hk
  obtain ⟨F,E⟩ := AnalyticElliptic.incomplete_analytic (w:=(p.1,π/2)) hk
  have fixed : ContDiffAt ℝ 1 (fun z : ℝ×ℝ => (z.1,π/2)) p := by fun_prop
  have fc := (show ContDiffAt ℝ 1 (fun z : ℝ×ℝ => firstIntegral z.1 z.2) (p.1,π/2) from F.contDiffAt).comp p fixed
  have ec := (show ContDiffAt ℝ 1 (fun z : ℝ×ℝ => secondIntegral z.1 z.2) (p.1,π/2) from E.contDiffAt).comp p fixed
  have Kc : ContDiffAt ℝ 1 (fun z : ℝ×ℝ => K z.1) p := fc
  have Ec : ContDiffAt ℝ 1 (fun z : ℝ×ℝ => Floquet.E z.1) p := ec
  have Q : ContDiffAt ℝ 1 (fun z : ℝ×ℝ => cellQ n z.1 z.2) p :=
    ((contDiffAt_const.mul (Kc.sub Ec)).add f.contDiffAt).sub e.contDiffAt
  have S : ContDiffAt ℝ 1 (fun z : ℝ×ℝ => speed z.1 z.2) p := by
    unfold speed; fun_prop (disch := exact (radicand_pos p.1 hk.1 hk.2 p.2).ne')
  unfold cellEndpoint cellU cellV
  fun_prop (disch := first | exact (speed_pos p.1 hk.1 hk.2 p.2).ne' | exact (show 1-p.1^2≠0 by nlinarith [hk.1,hk.2]))

/-- A nonzero scalar determinant gives a local inverse of the two-coordinate endpoint map. -/
theorem cellEndpoint_regular_chart {n : ℝ} {p : ℝ×ℝ} (hk : p.1∈Ioo 0 1) (nonzero : cellAlpha n p.1 p.2≠0) :
    ∃ e : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ), p∈e.source ∧ (e : (ℝ×ℝ) → (ℝ×ℝ))=cellEndpoint n := by
  let F := cellEndpoint n
  let L := fderiv ℝ F p
  have H := (cellEndpoint_contDiffAt n hk).hasStrictFDerivAt one_ne_zero
  have kcol := H.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have acol := H.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  let uk := deriv (fun x => cellU n x p.2) p.1
  let vk := deriv (fun x => cellV n x p.2) p.1
  let ua := deriv (cellU n p.1) p.2
  let va := deriv (cellV n p.1) p.2
  have ukd : (L (1,0)).1=uk := ((hasFDerivAt_fst (𝕜:=ℝ)).comp_hasDerivAt _ kcol).deriv.symm
  have vkd : (L (1,0)).2=vk := ((hasFDerivAt_snd (𝕜:=ℝ)).comp_hasDerivAt _ kcol).deriv.symm
  have uad : (L (0,1)).1=ua := ((hasFDerivAt_fst (𝕜:=ℝ)).comp_hasDerivAt _ acol).deriv.symm
  have vad : (L (0,1)).2=va := ((hasFDerivAt_snd (𝕜:=ℝ)).comp_hasDerivAt _ acol).deriv.symm
  have cx : L (1,0)=(uk,vk) := Prod.ext ukd vkd
  have cy : L (0,1)=(ua,va) := Prod.ext uad vad
  have det := real_cell_restricted_determinant hk n p.2
  have ne : ua*vk-uk*va≠0 := det.trans_ne (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hk.1.ne') nonzero)
    (mul_ne_zero (sqrt_pos.mpr (by nlinarith [hk.1,hk.2])).ne' (pow_ne_zero 2 (speed_pos _ hk.1 hk.2 _).ne')))
  let D := ua*vk-uk*va
  have dn : D≠0 := ne
  have surj : Function.Surjective L := by
    rintro ⟨u,w⟩
    refine ⟨((ua*w-va*u)/D) • (1,0)+((vk*u-uk*w)/D) • (0,1),?_⟩
    rw [map_add,map_smul,map_smul,cx,cy];ext <;> simp [smul_eq_mul] <;> field_simp [dn] <;> dsimp only [D] <;> ring
  let eqv := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr ((LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mpr surj))
    (LinearMap.range_eq_top.mpr surj)
  have he : HasStrictFDerivAt F (eqv : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) p := H
  exact ⟨he.toOpenPartialHomeomorph F,he.mem_toOpenPartialHomeomorph_source,rfl⟩

private theorem interior_inclusion {X : Type*} [TopologicalSpace X] (B : Set X) :
    IsLocalHomeomorphOn ((↑) : B → X) (((↑) : B → X) ⁻¹' interior B) := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro x hx
  let U := ((↑) : B → X) ⁻¹' interior B
  refine ⟨U,(isOpen_interior.preimage continuous_subtype_val).mem_nhds hx,?_⟩
  have emb : Topology.IsEmbedding (U.domRestrict ((↑) : B → X)) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  refine ⟨emb,?_⟩
  have ran : range (U.domRestrict ((↑) : B → X))=interior B := by
    ext z;constructor
    · rintro ⟨i,rfl⟩;exact i.2
    · intro h; exact ⟨⟨⟨z,interior_subset h⟩,h⟩,rfl⟩
  rw [ran];exact isOpen_interior

private theorem card_in_sheet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Y) {y : Y} (cover : IsEvenlyCovered F y (F ⁻¹' {y})) :
    ∀ᶠ z in 𝓝 y, (F ⁻¹' {z}).encard=(F ⁻¹' {y}).encard := by
  obtain ⟨disc,O,base,openO,pre,H,proj⟩ := cover
  filter_upwards [openO.mem_nhds base] with z hz
  have same : IsEvenlyCovered F z (F ⁻¹' {y}) := ⟨disc,O,hz,openO,pre,H,proj⟩
  exact encard_congr same.fiberHomeomorph.toEquiv.symm

/-- Above the threshold, the fiber cardinal is locally constant. A compact
rectangle contains every nearby physical source in its interior, so the regular
endpoint map is evenly covered there. -/
theorem zero_count_regular_sheets {n v u : ℝ} (hn : 1≤n) (hv : 0<v) (above : criticalValue v n<u) :
    ∀ᶠ t in 𝓝 u, (physicalFiber n t v).encard=(physicalFiber n u v).encard := by
  let M := |u|+1
  have cap : u<M := by dsimp [M];linarith [le_abs_self u]
  obtain ⟨a,b,ap,b1,guard⟩ := fixed_target_modulus_bounds hv (show 0≤M by dsimp [M];positivity)
  let B := Icc (a/2) ((b+1)/2) ×ˢ Icc (-(π/2)) π
  have modMem {p : ℝ×ℝ} (hp : p∈B) : p.1∈Ioo 0 1 := ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩
  have compact : IsCompact B := isCompact_Icc.prod isCompact_Icc
  let : CompactSpace B := isCompact_iff_compactSpace.mp compact
  let F := B.domRestrict (cellEndpoint n)
  have ct : Continuous F := continuousOn_iff_continuous_domRestrict.mp (fun p hp => (cellEndpoint_contDiffAt n (modMem hp)).continuousAt.continuousWithinAt)
  have inner {z : ℝ×ℝ} {t : ℝ} (hz : z∈physicalFiber n t v) (small : t≤M) : z∈interior B := by
    obtain ⟨⟨hk,strip,eq⟩,val⟩ := hz
    obtain ⟨l,hl,r,hr,_,_,region⟩ := real_cell_positive_interval hk hn
    have arc := (region _ strip).mp (eq.symm ▸ hv)
    have kb := guard n z.1 z.2 hn hk strip.1 eq (val.le.trans small)
    rw [show B=Icc (a/2) ((b+1)/2) ×ˢ Icc (-(π/2)) π from rfl,interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨⟨by linarith [kb.1],by linarith [kb.2]⟩,hl.1.trans arc.1,arc.2.trans hr.2⟩
  have equiv (t : ℝ) (small : t≤M) : (physicalFiber n t v) ≃ (F ⁻¹' {(t,v)}) :=
    { toFun := fun z => ⟨⟨z.1,interior_subset (inner z.2 small)⟩,Prod.ext z.2.2 z.2.1.2.2⟩
      invFun := fun z => ⟨z.1.1,⟨modMem z.1.2,z.1.2.2,congrArg Prod.snd z.2⟩,congrArg Prod.fst z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let T := F ⁻¹' {(u,v)}
  have physical {x : B} (ht : x∈T) : (x:ℝ×ℝ)∈physicalFiber n u v :=
    ⟨⟨modMem x.2,x.2.2,congrArg Prod.snd ht⟩,congrArg Prod.fst ht⟩
  have inB : MapsTo ((↑) : B → ℝ×ℝ) T (interior B) := fun x hx => inner (physical hx) cap.le
  let R := {p : ℝ×ℝ | p.1∈Ioo 0 1 ∧ cellAlpha n p.1 p.2≠0}
  have localF : IsLocalHomeomorphOn (cellEndpoint n) R := by
    intro z hz;obtain ⟨e,he,eq⟩ := cellEndpoint_regular_chart hz.1 hz.2
    exact ⟨e,he,eq.symm⟩
  have regular : MapsTo ((↑) : B → ℝ×ℝ) T R := by
    intro x hx
    have hz := physical hx
    refine ⟨hz.1.1,?_⟩;intro zero
    let p := criticalPointAt v n
    have selected := (fixed_target_global_minimum hn hv).1
    have alt := (criticalAmplitude_spec hz.1.1 hn)
    have angle := (real_cell_unique_root hz.1.1 hn).unique
      ⟨hz.1.2.1,hz.1.2.2.symm ▸ hv,zero⟩ ⟨Ioo_subset_Icc_self alt.1,alt.2⟩
    have modEq := (criticalTarget_range hn).injOn hz.1.1 selected.1
      (show criticalTarget n x.1.1=criticalTarget n p.1 by
        change cellV n x.1.1 (criticalAmplitude n x.1.1)=_;rw [←angle];exact hz.1.2.2.trans selected.2.2.symm)
    have same : (x:ℝ×ℝ)=p := Prod.ext modEq (angle.trans (congrArg (criticalAmplitude n) modEq))
    have equality : criticalValue v n=u := by change cellU n p.1 p.2=u;rw [←same];exact hz.2
    exact above.ne equality
  have localRestr : IsLocalHomeomorphOn F T := localF.comp ((interior_inclusion B).mono (show T⊆_ from inB)) regular
  have cover : IsEvenlyCovered F (u,v) (F ⁻¹' {(u,v)}) :=
    IsEvenlyCovered.of_openPartialHomeomorph ct (fun x hx => by obtain ⟨e,he,hf⟩ := localRestr x hx; exact ⟨e,he,hf.symm⟩)
  have line : ContinuousAt (fun t : ℝ => (t,v)) u := continuousAt_id.prodMk continuousAt_const
  filter_upwards [line.tendsto.eventually (card_in_sheet F cover),Iio_mem_nhds cap] with t equal small
  exact (encard_congr (equiv t small.le)).trans (equal.trans (encard_congr (equiv u cap.le)).symm)

/-- Connectedness of the regular target interval propagates the two local
fold branches all the way to every value above the critical minimum. -/
theorem zero_count_above_threshold {n v u : ℝ} (hn : 1≤n) (hv : 0<v) (above : criticalValue v n<u) :
    (physicalFiber n u v).encard=2 := by
  let I := Ioi (criticalValue v n)
  let count := fun t : I => (physicalFiber n t.1 v).encard
  have locally : IsLocallyConstant count := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t; exact continuousAt_subtype_val.tendsto.eventually (zero_count_regular_sheets hn hv t.2)
  have pick : ∀ᶠ t in 𝓝[>] (criticalValue v n), t∈I ∧ (physicalFiber n t v).encard=2 := by
    filter_upwards [self_mem_nhdsWithin,zero_count_near_threshold hn hv] with t gt fold
    obtain ⟨x,y,hx,hy,eq⟩ := fold
    refine ⟨gt,eq ▸ encard_pair ?_⟩
    exact fun e => (hx.trans hy).ne (congrArg Prod.fst e)
  obtain ⟨t,gt,two⟩ := pick.exists
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  exact (locally.apply_eq_of_isPreconnected isPreconnected_univ (x:=⟨u,above⟩) (y:=⟨t,gt⟩) trivial trivial).trans two

theorem zero_count_positive_cell {n v : ℝ} (hn : 1≤n) (hv : 0<v) (u : ℝ) :
    (physicalFiber n u v).encard =
      if u<criticalValue v n then 0 else if u=criticalValue v n then 1 else 2 := by
  obtain ⟨below,atMin⟩ := zero_count_lower_fibers hn hv
  rcases lt_trichotomy u (criticalValue v n) with h|rfl|h
  · simp [below u h,h]
  · simp [atMin]
  · simp [h.not_gt,h.ne',zero_count_above_threshold hn hv h]

end SE2Inverse.ZeroHeading
