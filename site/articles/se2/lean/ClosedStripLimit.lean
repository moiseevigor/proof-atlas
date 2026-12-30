import SE2Conjugate.ClosedStripEmbedding

noncomputable section
namespace JacobiConcrete
open Set Real Filter Topology FirstRoot
open scoped Topology

/-- Collapse holds for any choice of midpoint, including sequences on either seam. -/
theorem closed_strip_pose_limit (σ : ℝ) (hs : σ^2=1) (v : ℕ → ClosedStrip)
    (hk : Tendsto (fun n => ((v n).2:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => closedStripPose σ (v n)) atTop (𝓝 ((0,0),1)) := by
  let θ (n : ℕ) := (full (v n).2 (v n).2.2.1 (v n).2.2.2).endpointTheta
    (stripPhase (v n)) (2*((v n).2:ℝ)*stripHalfTime (v n))
  let P (n : ℕ) := (closedStripPose σ (v n)).1
  have side : Tendsto (fun n => ((v n).2:ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hk,.of_forall fun n => (v n).2.2.1⟩
  have estimates (ε : ℝ) (he : 0<ε) : ∀ᶠ n in atTop,
      |(P n).1| < ε ∧ |(P n).2| < ε ∧ |θ n| < ε := by
    filter_upwards [side.eventually (first_strip_collapses he)] with n bound
    let J := full (v n).2 (v n).2.2.1 (v n).2.2.2
    have hp : stripHalfTime (v n) ∈ Icc J.p0 J.p1 :=
      (J.patchCoordinate.symm (projIcc 0 1 zero_le_one ((v n).1:ℝ))).property
    obtain ⟨hr,ht⟩ := bound (v n).2.2 σ (stripPhase (v n)) _ hs hp
    change sqrt ((P n).1^2+(P n).2^2)<ε at hr
    have sum := (sqrt_lt' he).mp hr
    exact ⟨abs_lt.mpr ⟨by nlinarith [sq_nonneg (P n).2],by nlinarith [sq_nonneg (P n).2]⟩,
      abs_lt.mpr ⟨by nlinarith [sq_nonneg (P n).1],by nlinarith [sq_nonneg (P n).1]⟩,ht⟩
  have lim (f : ℕ → ℝ) (H : ∀ ε>0, ∀ᶠ n in atTop, |f n|<ε) : Tendsto f atTop (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun ε he => by simpa [Real.dist_eq] using H ε he
  have x := lim _ (fun ε he => (estimates ε he).mono fun _ h => h.1)
  have y := lim _ (fun ε he => (estimates ε he).mono fun _ h => h.2.1)
  have t := lim _ (fun ε he => (estimates ε he).mono fun _ h => h.2.2)
  have ang := Circle.exp.continuous.continuousAt.tendsto.comp t
  rw [Circle.exp_zero] at ang
  exact (x.prodMk_nhds y).prodMk_nhds ang

/-- Endpoints along a collapsing sequence, together with the identity, give
the explicit compact target from the manuscript. -/
theorem closed_strip_compact_counterexample (σ : ℝ) (hs : σ^2=1) (v : ℕ → ClosedStrip)
    (hk : Tendsto (fun n => ((v n).2:ℝ)) atTop (𝓝 0)) :
    let C := insert ((0,0),1) (range (fun n => closedStripPose σ (v n)))
    IsCompact C ∧ ¬ IsCompact (closedStripPose σ ⁻¹' C) := by
  intro C
  refine ⟨(closed_strip_pose_limit σ hs v hk).isCompact_insert_range,?_⟩
  intro hc
  let m (w : ClosedStrip) : ℝ := w.2
  have cont : Continuous m := continuous_subtype_val.comp continuous_snd
  have mem : (0:ℝ) ∈ m '' (closedStripPose σ ⁻¹' C) :=
    (hc.image cont).isClosed.mem_of_tendsto hk (.of_forall fun n =>
      ⟨v n,Or.inr (mem_range_self n),rfl⟩)
  obtain ⟨w,_,hw⟩ := mem
  exact w.2.2.1.ne' hw

private theorem exists_collapsing_strip_sequence : ∃ v : ℕ → ClosedStrip,
    Tendsto (fun n => ((v n).2:ℝ)) atTop (𝓝 0) := by
  let v (n : ℕ) : ClosedStrip := (⟨0,left_mem_Icc.mpr zero_le_one⟩,
    ⟨(1:ℝ)/(n+1+1),by
      constructor
      · positivity
      · apply (div_lt_one (by positivity)).mpr
        linarith [Nat.cast_nonneg (α:=ℝ) n]⟩)
  have hk : Tendsto (fun n => ((v n).2:ℝ)) atTop (𝓝 0) := by
    simpa [v,Function.comp_def,Nat.cast_add] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
  exact ⟨v,hk⟩

theorem fundamental_strip_not_proper (σ : ℝ) (hs : σ^2=1) :
    ¬ IsProperMap (fun v : Icc (0:ℝ) (π/2) × Modulus =>
      closedStripPose σ (stripAmplitudeCoordinate v.1,v.2)) := by
  intro proper
  let e := stripAmplitudeCoordinate.prodCongr (Homeomorph.refl Modulus)
  have total : IsProperMap (closedStripPose σ) := by
    convert proper.comp e.symm.isProperMap using 1
    funext w
    exact congrArg (closedStripPose σ) (e.apply_symm_apply w).symm
  obtain ⟨v,hk⟩ := exists_collapsing_strip_sequence
  obtain ⟨hc,hn⟩ := closed_strip_compact_counterexample σ hs v hk
  exact hn (total.isCompact_preimage hc)
/-- The identity is the unique missing limit point of the physical strip. -/
theorem closed_strip_image_closure (σ : ℝ) (hs : σ^2=1) :
    closure (range (closedStripPose σ)) = insert ((0,0),1) (range (closedStripPose σ)) := by
  let f := puncturedStripPose σ hs
  have image : Subtype.val '' range f = range (closedStripPose σ) := by
    ext p
    exact ⟨fun ⟨_,⟨v,rfl⟩,h⟩ => ⟨v,h⟩,fun ⟨v,h⟩ => ⟨f v,mem_range_self v,h⟩⟩
  have closed : IsClosed (range f) := (closed_strip_pose_proper σ hs).isClosedMap.isClosed_range
  apply le_antisymm
  · intro p hp
    by_cases id : p = ((0,0),1)
    · exact Or.inl id
    let x := (⟨p,id⟩ : {w : (ℝ × ℝ) × Circle // w ≠ ((0,0),1)})
    have hit : x ∈ closure (range f) := closure_subtype.mpr (image.symm ▸ hp)
    rw [closed.closure_eq] at hit
    obtain ⟨v,h⟩ := hit
    exact Or.inr ⟨v,congrArg Subtype.val h⟩
  · apply insert_subset
    · obtain ⟨v,hk⟩ := exists_collapsing_strip_sequence
      exact mem_closure_of_tendsto (closed_strip_pose_limit σ hs v hk) (.of_forall fun n => mem_range_self (v n))
    · exact subset_closure
end JacobiConcrete
