import SE2Conjugate.SheetOctants
import SE2Conjugate.HalfAngleAtlas
import SE2Conjugate.CellCount

noncomputable section
namespace JacobiCore
open Set

/-- On either open bracket the physical endpoint lies in the prescribed octant.
The manuscript cell index is j+1 and its sign is (-1)^j. -/
theorem physical_sheet_octant (J : JacobiCore) (j : ℕ) {p τ branch : ℝ}
    (phase : τ ∈ Ioo 0 J.K)
    (bracket : (branch = -1 ∧ p ∈ Ioo (J.toJacobiFull.pL j) (J.toJacobiFull.eL j)) ∨
      (branch = 1 ∧ p ∈ Ioo (J.toJacobiFull.eR j) (J.toJacobiFull.bR j))) :
    let target := J.halfAngleTarget 1 (τ-p) (2*J.k*p)
    0 < target.1.1 ∧ 0 < (-1:ℝ)^j * target.1.2 ∧
      0 < (branch * (-1:ℝ)^j) * target.2 := by
  let F := J.toJacobiFull
  have left := F.pL_mem j
  have right := F.bR_mem j
  have next := F.pL_succ_mem j
  have center := F.eL_le j
  have after := F.eR_ge j
  have bounds : p ∈ Ioo (F.pL j) (F.pL (j+1)) ∧ 0 < branch*(-1:ℝ)^j*(-J.s p) := by
    rcases bracket with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · have hp := h.2.trans_le center
      have sn := F.signed_s_pos j ⟨left.1.trans h.1,hp⟩
      change 0 < (-1:ℝ)^j * J.s p at sn
      exact ⟨⟨h.1,hp.trans (right.1.trans (right.2.trans next.1))⟩,by simpa using sn⟩
    · have hp := after.trans_lt h.1
      have hi := h.2.trans right.2
      have sn := F.signed_s_pos_R j ⟨hp,hi.trans (by nlinarith [F.K_pos])⟩
      change 0 < (-1:ℝ)^(j+1) * J.s p at sn
      exact ⟨⟨left.2.trans hp,hi.trans next.1⟩,by simpa [pow_succ] using sn⟩
  have pp : 0 < p := by
    have H := left.1.trans bounds.1.1
    have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) F.K_pos.le
    nlinarith [F.K_pos]
  have signs := SE2Fold.Octants.coordinate_octant (F.toJacobiInit.q_pos pp)
    (J.d_pos τ) (J.d_pos p) J.k_pos (J.s_pos_of_mem_Ioc ⟨phase.1,phase.2.le⟩)
    (J.c_pos τ ⟨phase.1.le,phase.2⟩) (F.signed_f1_pos_cell j bounds.1) bounds.2
  simpa only [half_angle_atlas,one_mul] using signs
/-- Reversing the spatial sign places every positive-half-time endpoint in U < 0. -/
theorem negative_copy_half_space (J : JacobiCore) {p : ℝ} (hp : 0 < p) (τ : ℝ) :
    (J.halfAngleTarget (-1) (τ-p) (2*J.k*p)).1.1 < 0 := by
  have pos := div_pos (mul_pos (J.toJacobiFull.toJacobiInit.q_pos hp) (J.d_pos τ)) (J.d_pos p)
  simpa only [half_angle_atlas,neg_one_mul,neg_lt_zero] using pos
end JacobiCore
