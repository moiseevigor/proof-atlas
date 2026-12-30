import SE2Conjugate.HalfAngleAtlas

noncomputable section
namespace JacobiCore
open Real Set

theorem cos_le_speed (J : JacobiCore) (u : ℝ) : |J.c u| ≤ J.d u := by
  apply abs_le_of_sq_le_sq _ (J.d_pos u).le
  nlinarith only [J.sc u,J.sd u,mul_nonneg (show 0≤1-J.k^2 by
    nlinarith only [mul_pos (sub_pos.mpr J.k_lt_one) (add_pos J.k_pos zero_lt_one)]) (sq_nonneg (J.s u))]

/-- Physical coordinate bounds for either rotation sign at every positive half-time. -/
theorem rotating_barrier_coordinates (J : JacobiCore) (σ τ p : ℝ) (hs : σ^2=1) (hp : 0<p) :
    let T := J.halfAngleTarget σ (τ-p) (2*J.k*p)
    let r := J.k*|J.s p|
    let q := J.toJacobiFull.toJacobiData.q p
    T.2≠0 → r∈Ioo (0:ℝ) 1 ∧ 0 < |J.c τ| ∧ |T.2|=r*|J.c τ|/J.d p ∧
      |T.1.1|=q*J.d τ/J.d p ∧ |T.1.2| ≤ |J.s τ| * (r+q) := by
  intro T _ _ hw
  let F := J.toJacobiFull.toJacobiData
  let q := F.q p
  let r := J.k*|J.s p|
  let z := |J.s τ|
  let h := |J.c τ|
  let d := J.d p
  have hd : 0<d := J.d_pos p
  have hq : 0<q := J.toJacobiFull.toJacobiInit.q_pos hp
  have w : |T.2| = r*h/d := by
    simp [T,J.half_angle_atlas,r,h,d,abs_mul,abs_div,abs_of_pos J.k_pos,abs_of_pos (J.d_pos p)]
  have wh : 0<r*h := by
    have H := abs_pos.mpr hw
    rw [w] at H
    exact (div_pos_iff_of_pos_right hd).mp H
  have hr0 : 0<r := pos_of_mul_pos_left wh (abs_nonneg _)
  have hh : 0<h := pos_of_mul_pos_right wh hr0.le
  have hr1 : r<1 := lt_of_le_of_lt (by simpa [r] using mul_le_mul_of_nonneg_left (J.abs_s_le_one p) J.k_pos.le) J.k_lt_one
  have hz : 0≤z := abs_nonneg _
  have sa : |σ|=1 := (sq_eq_one_iff.mp hs).elim (fun e => by simp [e]) (fun e => by simp [e])
  have U : |T.1.1| = q*J.d τ/d := by
    simp [T,J.half_angle_atlas,abs_mul,abs_div,sa,abs_of_pos hd,abs_of_pos (J.d_pos τ),
      F,d,abs_of_pos (J.toJacobiFull.toJacobiInit.q_pos hp),q]
  have f : |F.f1 p| ≤ |J.c p| * q+d*|J.s p| := by
    change |J.c p*(J.eps p-p)-J.d p*J.s p|≤_
    have e : J.eps p-p= -q := by change _= -(p-J.eps p); ring
    rw [e]
    simpa [abs_mul,abs_of_pos hq,abs_of_pos hd,d] using abs_sub (J.c p*(-q)) (d*J.s p)
  have V : |T.1.2| ≤ z*(r+q) := by
    have idv : |T.1.2|=J.k*|F.f1 p| * z/d := by
      simp [T,J.half_angle_atlas,abs_mul,abs_div,sa,abs_of_pos J.k_pos,abs_of_pos (J.d_pos p),F,z,d]
    rw [idv,div_le_iff₀ hd]
    have b : J.k*|J.c p| ≤ d := (mul_le_mul_of_nonneg_right J.k_lt_one.le (abs_nonneg (J.c p))).trans
      (by simpa [d] using J.cos_le_speed p)
    have step := mul_le_mul_of_nonneg_left f J.k_pos.le
    have cq := mul_le_mul_of_nonneg_right b hq.le
    apply le_trans (mul_le_mul_of_nonneg_right step hz)
    dsimp [r]; nlinarith only [mul_le_mul_of_nonneg_right cq hz]
  exact ⟨⟨hr0,hr1⟩,hh,w,U,V⟩
end JacobiCore
