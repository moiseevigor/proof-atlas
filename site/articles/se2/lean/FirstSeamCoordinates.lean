import SE2Conjugate.PhysicalSheetOctants

noncomputable section
namespace JacobiCore

/-- At the lower seam the target itself determines the squared modulus. -/
theorem lower_seam_recovers_modulus (J : JacobiCore) :
    let p := J.toJacobiFull.pL 0
    let T := J.halfAngleTarget 1 (0-p) (2*J.k*p)
    0 < T.1.1 ∧ T.1.2 = 0 ∧ T.2 < 0 ∧
      J.k^2 = T.2^2*(1+T.1.1^2)/(T.1.1^2*(1+T.2^2)) := by
  let F := J.toJacobiFull
  let p := F.pL 0
  let U := F.toJacobiData.q p / J.d p
  let W := -J.k * J.s p / J.d p
  have dn := (J.d_pos p).ne'
  have up : 0 < U := div_pos (F.toJacobiInit.q_pos (F.pL_pos 0)) (J.d_pos p)
  have sn := F.signed_s_pos 0 (F.pL_mem 0)
  change 0 < (-1:ℝ)^0*J.s p at sn
  simp only [pow_zero,one_mul] at sn
  have wn : W < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr J.k_pos) sn) (J.d_pos p)
  have root := F.f1_pL 0
  change J.c p*(J.eps p-p)-J.d p*J.s p=0 at root
  have uc : U*J.c p = -J.s p := by
    change ((p-J.eps p)/J.d p)*J.c p = _
    field_simp [dn]
    linear_combination -root
  have circle : J.s p^2*(1+U^2)=U^2 := by
    linear_combination U^2*(J.sc p) - (U*J.c p-J.s p)*uc
  have wd : W*J.d p = -J.k*J.s p := by dsimp [W]; field_simp
  have speed : W^2 = J.k^2*J.s p^2*(1+W^2) := by
    linear_combination (W*J.d p-J.k*J.s p)*wd - W^2*(J.sd p)
  have recovers : J.k^2=W^2*(1+U^2)/(U^2*(1+W^2)) := by
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ up.ne') (by positivity))).2
    linear_combination -(1+U^2)*speed - J.k^2*(1+W^2)*circle
  simpa only [half_angle_atlas,J.d0,J.s0,J.c0,one_mul,mul_one,mul_zero,zero_div] using
    And.intro up (And.intro (rfl : (0:ℝ)=0) (And.intro wn recovers))

/-- The upper seam has W = 0 and strictly positive planar coordinates. -/
theorem upper_seam_coordinates (J : JacobiCore) :
    let p := J.toJacobiFull.eL 0
    let T := J.halfAngleTarget 1 (J.K-p) (2*J.k*p)
    0 < T.1.1 ∧ 0 < T.1.2 ∧ T.2 = 0 := by
  let F := J.toJacobiFull
  let p := F.eL 0
  have pp := (F.pL_pos 0).trans (F.pL_lt_eL 0)
  have f := F.signed_f1_pos_cell 0 ⟨F.pL_lt_eL 0,
    (F.eL_le 0).trans_lt ((F.bR_mem 0).1.trans ((F.bR_mem 0).2.trans (F.pL_succ_mem 0).1))⟩
  simp only [pow_zero,one_mul] at f
  simp only [half_angle_atlas,J.cK,J.sK,one_mul,mul_one,mul_zero,zero_div]
  exact ⟨div_pos (mul_pos (F.toJacobiInit.q_pos pp) (J.d_pos J.K)) (J.d_pos p),
    ⟨div_pos (mul_pos J.k_pos f) (J.d_pos p),trivial⟩⟩
end JacobiCore
