import SE2Conjugate.TargetGraphRoot
import SE2Conjugate.AcuteZeroRange

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set

/-- The upper endpoint is excluded even when the target level equals it. -/
theorem target_zero_below_ceiling {V w a u : ℝ} (hv : 1 < V) (hw : 0 < w)
    (ha : |a| < 1) (an : a ≠ 0) (hm : targetModulus V w a u ∈ Ioo (cutoff w a) 1)
    (root : targetResidual false 0 V w a u = 0) :
    required V w a < sqrt (1 - cutoff w a) * (artanh (sqrt (cutoff w a)) - sqrt (cutoff w a)) := by
  have C := cutoff_bounds hw ha
  have B := AcuteDrift.acute_zero_range (show cutoff w a ∈ Ioo (0:ℝ) 1 from ⟨C.1,C.2.1⟩)
  have eqn : AcuteDrift.level 0 (cutoff w a) (targetModulus V w a u) = required V w a :=
    (target_root_iff false 0 hv hw ha an hm).mp root
  exact eqn ▸ (B.mapsTo hm).2

/-- The finite ceiling decides existence and uniqueness in the original target coordinate. -/
theorem target_zero_unique_iff {V w a : ℝ} (hv : 1 < V) (hw : 0 < w)
    (ha : |a| < 1) (an : a ≠ 0) :
    (∃! u, 0 < u ∧ targetModulus V w a u ∈ Ioo (cutoff w a) 1 ∧
      targetResidual false 0 V w a u = 0) ↔
    required V w a < sqrt (1 - cutoff w a) * (artanh (sqrt (cutoff w a)) - sqrt (cutoff w a)) := by
  constructor
  · rintro ⟨u, ⟨_, hm, root⟩, _⟩
    exact target_zero_below_ceiling hv hw ha an hm root
  · intro below
    have C := cutoff_bounds hw ha
    have B := AcuteDrift.acute_zero_range (show cutoff w a ∈ Ioo (0:ℝ) 1 from ⟨C.1,C.2.1⟩)
    obtain ⟨m, hm, eqn⟩ := B.surjOn (show required V w a ∈ Ioo _ _ from
      ⟨(branch_inputs hw hv ha an).1, below⟩)
    let u := axial V w a m
    have pos : 0 < u := axial_positive hv hw ha an hm
    have M := (target_axial_inverse hv hw ha an pos hm).mpr rfl
    have dom : targetModulus V w a u ∈ Ioo (cutoff w a) 1 := M.symm ▸ hm
    refine ⟨u, ⟨pos, dom, (target_root_iff false 0 hv hw ha an dom).mpr ?_⟩, ?_⟩
    · rw [M]
      exact eqn
    · rintro z ⟨hz, inside, root⟩
      have E : AcuteDrift.level 0 (cutoff w a) (targetModulus V w a z) = required V w a :=
        (target_root_iff false 0 hv hw ha an inside).mp root
      exact ((target_axial_inverse hv hw ha an hz hm).mp (B.injOn inside hm (E.trans eqn.symm))).symm

end SE2Inverse.SignedBranch
