import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import SE2Conjugate.ClosedStripTime
import SE2Conjugate.FirstStripConfinement
import SE2Conjugate.RectifiedEndpoint

noncomputable section
namespace JacobiConcrete
open Set Real FirstRoot AmplitudeChart

abbrev ClosedStrip := Icc (0:ℝ) 1 × Modulus

def stripHalfTime (v : ClosedStrip) := closedStripTime (v.1,v.2)
def stripPhase (v : ClosedStrip) :=
  firstIntegral v.2 (arcsin (sqrt v.1)) - stripHalfTime v

private theorem halfTime_cont : Continuous stripHalfTime :=
  closed_strip_time_continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem closed_strip_phase_continuous : Continuous stripPhase := by
  apply Continuous.sub _ halfTime_cont
  apply continuous_iff_continuousAt.mpr
  intro v
  apply (firstIntegral_joint_continuousAt _ _ v.2.2.1 v.2.2.2).comp (f := fun q : ClosedStrip =>
    ((q.2:ℝ),arcsin (sqrt (q.1:ℝ))))
  fun_prop

def closedStripPose (σ : ℝ) (v : ClosedStrip) : (ℝ × ℝ) × Circle :=
  let J := full v.2 v.2.2.1 v.2.2.2
  let t := 2*(v.2:ℝ)*stripHalfTime v
  ((J.endpointX σ (stripPhase v) t,J.endpointY σ (stripPhase v) t),
    Circle.exp (J.endpointTheta (stripPhase v) t))

theorem closed_strip_pose_continuous (σ : ℝ) : Continuous (closedStripPose σ) := by
  let S (v : ClosedStrip) : V3 := ![2*(v.2:ℝ)*stripHalfTime v,(v.2:ℝ)*stripPhase v,(v.2:ℝ)]
  have CS : Continuous S := by
    apply continuous_pi
    intro i
    have K : Continuous (fun v : ClosedStrip => (v.2:ℝ)) := continuous_subtype_val.comp continuous_snd
    fin_cases i
    · exact (continuous_const.mul K).mul halfTime_cont
    · exact K.mul closed_strip_phase_continuous
    · exact K
  let R (v : ClosedStrip) := rectifiedEndpoint σ (S v)
  have CR : Continuous R := continuous_iff_continuousAt.mpr fun v =>
    ((rectified_deriv σ (S v) v.2.2.1 v.2.2.2).continuousAt.comp CS.continuousAt)
  have C (i : Fin 3) := (continuous_apply i).comp CR
  convert ((C 0).prodMk (C 1)).prodMk (Circle.exp.continuous.comp (C 2)) using 1
  funext v
  have E := rectified_eq_concrete σ (S v) v.2.2.1 v.2.2.2
  simp [R,E,S,closedStripPose,v.2.2.1.ne']

/-- A compact target away from the identity has compact inverse image on the
closed strip. Both angular endpoints belong to the parameter domain. -/
theorem closed_strip_compact_preimage (σ : ℝ) (hs : σ^2=1)
    {C : Set ((ℝ × ℝ) × Circle)} (hc : IsCompact C) (away : ((0,0),1) ∉ C) :
    IsCompact (closedStripPose σ ⁻¹' C) := by
  obtain ⟨δ,hδ,conf⟩ := first_strip_compact_pose hc away
  let box := Icc δ (1-δ)
  let embed (u : Icc (0:ℝ) 1 × box) : ClosedStrip :=
    (u.1, ⟨u.2, lt_of_lt_of_le hδ.1 u.2.property.1,
      lt_of_le_of_lt u.2.property.2 (by linarith [hδ.1])⟩)
  have E : Continuous embed := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have B : IsCompact (range embed) := isCompact_range E
  apply B.of_isClosed_subset (hc.isClosed.preimage (closed_strip_pose_continuous σ))
  intro v hv
  have H := conf v.2 v.2.2 σ (stripPhase v) (stripHalfTime v) hs
    (((full v.2 v.2.2.1 v.2.2.2).patchCoordinate.symm
      (projIcc 0 1 zero_le_one (v.1:ℝ))).property) hv
  exact ⟨(v.1,⟨v.2,H⟩),rfl⟩

theorem closed_strip_pose_ne_identity (σ : ℝ) (hs : σ^2=1) (v : ClosedStrip) :
    closedStripPose σ v ≠ ((0,0),1) := by
  let J := core v.2 v.2.2.1 v.2.2.2
  let F := J.toJacobiFull
  have hp : F.p0 ≤ stripHalfTime v := ((F.patchCoordinate.symm
    (projIcc 0 1 zero_le_one (v.1:ℝ))).property).1
  have hk : F.K ≤ stripHalfTime v := by
    simpa using (le_trans (F.pL_mem 0).1.le hp)
  have lower := J.half_period_radius_lower σ (stripPhase v) (stripHalfTime v) hs hk
  intro eq
  have hx := congrArg (fun w : (ℝ × ℝ) × Circle => w.1.1) eq
  have hy := congrArg (fun w : (ℝ × ℝ) × Circle => w.1.2) eq
  change F.endpointX σ (stripPhase v) (2*J.k*stripHalfTime v) = 0 at hx
  change F.endpointY σ (stripPhase v) (2*J.k*stripHalfTime v) = 0 at hy
  change 2*(F.K-F.E) ≤ sqrt ((F.endpointX _ _ _)^2+(F.endpointY _ _ _)^2) at lower
  simp [hx,hy] at lower
  linarith [F.E_lt_K]

def puncturedStripPose (σ : ℝ) (hs : σ^2=1) (v : ClosedStrip) :
    {w : (ℝ × ℝ) × Circle // w ≠ ((0,0),1)} :=
  ⟨closedStripPose σ v,closed_strip_pose_ne_identity σ hs v⟩

theorem closed_strip_pose_proper (σ : ℝ) (hs : σ^2=1) : IsProperMap (puncturedStripPose σ hs) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨(closed_strip_pose_continuous σ).subtype_mk _,?_⟩
  intro C hc
  have away : ((0,0),1) ∉ Subtype.val '' C := by
    rintro ⟨v,_,eq⟩
    exact v.property eq
  have compact := closed_strip_compact_preimage σ hs (hc.image continuous_subtype_val) away
  convert compact using 1
  ext v
  exact ⟨fun h => ⟨puncturedStripPose σ hs v,h,rfl⟩,fun ⟨w,hw,eq⟩ =>
    show puncturedStripPose σ hs v ∈ C from (Subtype.ext eq : w = puncturedStripPose σ hs v) ▸ hw⟩

end JacobiConcrete
