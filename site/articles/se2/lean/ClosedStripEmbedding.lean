import SE2Conjugate.ClosedStripPose
import SE2Conjugate.ReflectedSeamIncidence
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace JacobiConcrete
open Set Real FirstRoot

def stripMidpoint (v : ClosedStrip) := firstIntegral v.2 (arcsin (sqrt v.1))
def stripTarget (σ : ℝ) (v : ClosedStrip) :=
  (core v.2 v.2.2.1 v.2.2.2).halfAngleTarget σ (stripPhase v) (2*(v.2:ℝ)*stripHalfTime v)

theorem strip_target_of_pose_eq {σ : ℝ} {a b : ClosedStrip}
    (h : closedStripPose σ a = closedStripPose σ b) : stripTarget σ a = stripTarget σ b := by
  let θ (v : ClosedStrip) := (full v.2 v.2.2.1 v.2.2.2).endpointTheta (stripPhase v) (2*(v.2:ℝ)*stripHalfTime v)
  have he : Circle.exp (θ a) = Circle.exp (θ b) := congrArg Prod.snd h
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp he
  have hw : tan (θ a/2)=tan (θ b/2) := by
    rw [show θ a/2=θ b/2+m*π by linarith [hm],tan_add_int_mul_pi]
  have hx := congrArg (fun w : (ℝ × ℝ) × Circle => w.1.1) h
  have hy := congrArg (fun w : (ℝ × ℝ) × Circle => w.1.2) h
  dsimp only [closedStripPose] at hx hy
  unfold stripTarget JacobiCore.halfAngleTarget
  change ((_,_),tan (θ a/2))=((_,_),tan (θ b/2))
  dsimp only [θ] at hw
  dsimp only [θ]
  unfold full at hx hy hw ⊢
  rw [hx,hy,hw]

private theorem positive_target_eq {σ : ℝ} (hs : σ≠0) {a b : ClosedStrip}
    (h : stripTarget σ a = stripTarget σ b) : stripTarget 1 a = stripTarget 1 b := by
  have form (s : ℝ) (v : ClosedStrip) :=
    (core v.2 v.2.2.1 v.2.2.2).half_angle_atlas s (stripMidpoint v) (stripHalfTime v)
  rw [show stripTarget σ a = _ from form σ a,show stripTarget σ b = _ from form σ b] at h
  rw [show stripTarget 1 a = _ from form 1 a,show stripTarget 1 b = _ from form 1 b]
  simp only [JacobiCore.half_angle_atlas,Prod.mk.injEq,one_mul,mul_right_inj' hs] at *
  exact h

theorem strip_target_lower (k : Modulus) :
    stripTarget 1 (⟨0,left_mem_Icc.mpr zero_le_one⟩,k) = lowerSeamTarget k := by
  let J := full k k.2.1 k.2.2
  let : Fact (J.p0 ≤ J.p1) := ⟨J.p0_lt_p1.le⟩
  have p : J.patchTime 0=J.p0 := by
    unfold JacobiFull.patchTime
    rw [projIcc_of_le_left _ le_rfl]
    exact congrArg Subtype.val J.patchCoordinate.symm.map_bot
  unfold stripTarget stripPhase stripHalfTime closedStripTime
  simp only [sqrt_zero,arcsin_zero,firstIntegral_zero]
  change (core k k.2.1 k.2.2).halfAngleTarget 1 (0-J.patchTime 0) (2*(k:ℝ)*J.patchTime 0)=_
  rw [p]; rfl

theorem strip_target_upper (k : Modulus) :
    stripTarget 1 (⟨1,right_mem_Icc.mpr zero_le_one⟩,k) = upperSeamTarget k := by
  let J := full k k.2.1 k.2.2
  let : Fact (J.p0 ≤ J.p1) := ⟨J.p0_lt_p1.le⟩
  have p : J.patchTime 1=J.p1 := by
    unfold JacobiFull.patchTime
    rw [projIcc_of_right_le _ le_rfl]
    exact congrArg Subtype.val J.patchCoordinate.symm.map_top
  unfold stripTarget stripPhase stripHalfTime closedStripTime
  simp only [sqrt_one,arcsin_one]
  change (core k k.2.1 k.2.2).halfAngleTarget 1 (J.K-J.patchTime 1) (2*(k:ℝ)*J.patchTime 1)=_
  rw [p]; rfl

def stripInterior (w : OpenAtlas) : ClosedStrip := (⟨w.1,Ioo_subset_Icc_self w.1.2⟩,w.2)

private theorem midpoint_interior (w : OpenAtlas) :
    stripMidpoint (stripInterior w) ∈ Ioo 0 (K w.2) := by
  let k := w.2
  have P := firstIntegral_strictMono k k.2.1 k.2.2
  have root : sqrt (w.1:ℝ) < 1 := by rw [Real.sqrt_lt' (by norm_num : (0:ℝ)<1)]; simpa using w.1.2.2
  constructor
  · simpa [stripMidpoint,stripInterior,firstIntegral_zero] using (P (arcsin_pos.mpr (Real.sqrt_pos.mpr w.1.2.1)))
  · exact P (arcsin_lt_pi_div_two.mpr root)

theorem strip_target_interior (w : OpenAtlas) :
    stripTarget 1 (stripInterior w) = signedAtlas 1 1 1 w := by
  let J := core w.2 w.2.2.1 w.2.2.2
  let F := J.toJacobiFull
  let τ := stripMidpoint (stripInterior w)
  let p := stripHalfTime (stripInterior w)
  have T := midpoint_interior w
  have sp : 0 < J.s τ := J.s_pos_of_mem_Ioc ⟨T.1,T.2.le⟩
  have cp := J.c_pos τ ⟨T.1.le,T.2⟩
  have spec := F.patch_time_spec (Ioo_subset_Icc_self w.1.2)
  have hsin : J.s τ = sqrt (w.1:ℝ) := by
    change sin (amplitude _ _ _ (firstIntegral _ (arcsin _)))=_
    simp only [stripInterior] 
    rw [amplitude_integral,Real.sin_arcsin]
    · linarith [Real.sqrt_nonneg (w.1:ℝ)]
    · exact (Real.sqrt_le_one.mpr w.1.2.2.le)
  have hz : F.J2 τ p=0 := by
    apply ((F.leftBracket 0).J2_eq_zero_iff spec.1 τ).2
    change J.s τ^2=(F.leftBracket 0).r p
    rw [hsin,Real.sq_sqrt w.1.2.1.le]
    exact spec.2.symm
  have eq := signed_endpoint_eq w 1 τ hz
  change stripTarget 1 (stripInterior w) = signedAtlas 1 (1*phaseSign (J.s τ)) (phaseSign (J.c τ)) w at eq
  simpa only [phaseSign,if_neg sp.not_gt,if_neg cp.not_gt,one_mul] using eq

private def lower (k : Modulus) : ClosedStrip := (⟨0,left_mem_Icc.mpr zero_le_one⟩,k)
private def upper (k : Modulus) : ClosedStrip := (⟨1,right_mem_Icc.mpr zero_le_one⟩,k)

private theorem classify_strip (v : ClosedStrip) :
    (∃ k, v=lower k) ∨ (∃ k, v=upper k) ∨ ∃ w, v=stripInterior w := by
  by_cases a : (v.1:ℝ)=0
  · exact Or.inl ⟨v.2,Prod.ext (Subtype.ext a) rfl⟩
  by_cases b : (v.1:ℝ)=1
  · exact Or.inr (Or.inl ⟨v.2,Prod.ext (Subtype.ext b) rfl⟩)
  exact Or.inr (Or.inr ⟨(⟨v.1,v.1.2.1.lt_of_ne (Ne.symm a),v.1.2.2.lt_of_ne b⟩,v.2),rfl⟩)

private theorem interior_signs (w : OpenAtlas) :
    0 < (stripTarget 1 (stripInterior w)).1.2 ∧ (stripTarget 1 (stripInterior w)).2 < 0 := by
  let J := core w.2 w.2.2.1 w.2.2.2
  have hp := (atlasSourcePoint w).property.choose_spec
  have H := J.physical_sheet_octant 0 (midpoint_interior w)
    (Or.inl ⟨rfl,hp⟩ : ((-1:ℝ) = -1 ∧ _ ) ∨ _)
  have signs := H.2
  simp only [pow_zero,mul_one,one_mul,neg_one_mul,Left.neg_pos_iff] at signs
  exact signs

theorem closed_strip_pose_injective (σ : ℝ) (hs : σ≠0) : Function.Injective (closedStripPose σ) := by
  intro a b eq
  have h := positive_target_eq hs (strip_target_of_pose_eq eq)
  have L (k : Modulus) : (stripTarget 1 (lower k)).1.2=0 := by
    rw [lower,strip_target_lower]; exact ((core k k.2.1 k.2.2).lower_seam_recovers_modulus).2.1
  have U (k : Modulus) : (stripTarget 1 (upper k)).2=0 := by
    rw [upper,strip_target_upper]; exact ((core k k.2.1 k.2.2).upper_seam_coordinates).2.2
  have UV (k : Modulus) : 0 < (stripTarget 1 (upper k)).1.2 := by
    rw [upper,strip_target_upper]; exact ((core k k.2.1 k.2.2).upper_seam_coordinates).2.1
  have lu (k l : Modulus) : stripTarget 1 (lower k) ≠ stripTarget 1 (upper l) := by
    intro hit; exact (UV l).ne' (hit ▸ L k)
  have li (k : Modulus) (w : OpenAtlas) : stripTarget 1 (lower k) ≠ stripTarget 1 (stripInterior w) := by
    intro hit; exact (interior_signs w).1.ne' (hit ▸ L k)
  have ui (k : Modulus) (w : OpenAtlas) : stripTarget 1 (upper k) ≠ stripTarget 1 (stripInterior w) := by
    intro hit; exact (interior_signs w).2.ne (hit ▸ U k)
  rcases classify_strip a with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨w,rfl⟩ <;>
    rcases classify_strip b with ⟨l,rfl⟩ | ⟨l,rfl⟩ | ⟨v,rfl⟩
  · rw [lower,lower,strip_target_lower,strip_target_lower] at h
    exact congrArg lower (lower_seam_embedding.injective h)
  · exact (lu k l h).elim
  · exact (li k v h).elim
  · exact (lu l k h.symm).elim
  · rw [upper,upper,strip_target_upper,strip_target_upper] at h
    exact congrArg upper (upper_seam_embedding.injective h)
  · exact (ui k v h).elim
  · exact (li l w h.symm).elim
  · exact (ui l w h.symm).elim
  · rw [strip_target_interior,strip_target_interior] at h
    exact congrArg stripInterior ((signed_atlas_embedding one_ne_zero one_ne_zero 1).2.injective h)

theorem closed_strip_pose_embedding (σ : ℝ) (hs : σ^2=1) : Topology.IsEmbedding (closedStripPose σ) := by
  have proper := closed_strip_pose_proper σ hs
  have nz : σ ≠ 0 := by rintro rfl; norm_num at hs
  have inj : Function.Injective (puncturedStripPose σ hs) := fun _ _ h =>
    closed_strip_pose_injective σ nz (congrArg Subtype.val h)
  have emb := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap proper.continuous inj proper.isClosedMap
  exact Topology.IsEmbedding.subtypeVal.comp emb.isEmbedding

/-- The manuscript amplitude B and normalized midpoint z give the same closed interval. -/
def stripAmplitudeCoordinate : Icc (0:ℝ) (π/2) ≃ₜ Icc (0:ℝ) 1 where
  toFun B := ⟨sin B^2,sq_nonneg _,by nlinarith [sin_sq_le_one (B:ℝ)]⟩
  invFun z := ⟨arcsin (sqrt z),arcsin_nonneg.mpr (sqrt_nonneg _),arcsin_le_pi_div_two _⟩
  left_inv B := by
    apply Subtype.ext
    have s := sin_nonneg_of_mem_Icc (show (B:ℝ) ∈ Icc 0 π from ⟨B.2.1,by linarith [B.2.2,pi_pos]⟩)
    simpa only [Real.sqrt_sq s] using (arcsin_sin (by linarith [B.2.1,pi_pos] : -(π/2)≤(B:ℝ)) B.2.2)
  right_inv z := by
    apply Subtype.ext
    change sin (arcsin (sqrt (z:ℝ)))^2=_
    rw [sin_arcsin (by linarith [sqrt_nonneg (z:ℝ)]) (sqrt_le_one.mpr z.2.2),sq_sqrt z.2.1]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem fundamental_strip_embedding (σ : ℝ) (hs : σ^2=1) :
    Topology.IsEmbedding (fun v : Icc (0:ℝ) (π/2) × Modulus =>
      closedStripPose σ (stripAmplitudeCoordinate v.1,v.2)) :=
  (closed_strip_pose_embedding σ hs).comp (stripAmplitudeCoordinate.prodCongr (Homeomorph.refl Modulus)).isEmbedding

end JacobiConcrete
