import SE2Conjugate.RayCuspPhysicalMoments
import SE2Conjugate.MaxwellJoin

noncomputable section
namespace JacobiConcrete
open Real Set

/-- At the transition the geometric radius is exactly twice the elliptic
drift. This identity holds on the entire admissible half-heading interval. -/
theorem ray_cusp_radius_twice_drift (n : ℕ) {α : ℝ} (ha : α ∈ Ioo (0:ℝ) (π/2)) :
    let k := maxwellTransition n α
    let A := maxwellAmplitude n k
    maxwellTransitionRadius n α = 2*(firstIntegral k A-secondIntegral k A) := by
  intro k A
  obtain ⟨hk,weight⟩ := maxwell_transition_spec n ha
  change k ∈ Ioo (0:ℝ) 1 at hk
  let J := full k hk.1 hk.2
  let p := J.toJacobiPeriodic.pM n
  let Q := firstIntegral k A-secondIntegral k A
  have ha' : A=amplitude k hk.1 hk.2 p := dif_pos hk
  have time : firstIntegral k A=p := ha' ▸ integral_amplitude ..
  have hp := lt_trans (mul_pos (by positivity) J.K_pos) (J.toJacobiPeriodic.pM_spec n).1.1
  have qid : Q = J.toJacobiData.q p := by dsimp only [Q]; rw [time,ha']; rfl
  have pos : 0 < Q := qid ▸ J.q_pos hp
  have sq := maxwell_scale_square n hk
  change (maxwellBranchScale n k)^2 = (J.toJacobiData.q p)^2-k^2*J.s p^2 at sq
  have hs : J.s p = sin A := by rw [ha']; rfl
  change k^2*sin A^2 = sin α^2 at weight
  rw [←qid,hs,weight] at sq
  change 2*√(sin α^2+(maxwellBranchScale n k)^2) = 2*Q
  rw [show sin α^2+(maxwellBranchScale n k)^2=Q^2 by linarith,sqrt_sq pos.le]

/-- First two coefficients of the actual cusp radius in the squared modulus
m, with a quantitative one-sided remainder for every fixed period. -/
theorem ray_cusp_radius_moments (n : ℕ) {α : ℝ} (ha : α ∈ Ioo (0:ℝ) (π/2))
    (small : (maxwellTransition n α)^2 ≤ 1/2) :
    let b := ((n+1:ℕ):ℝ)*π
    let m := (maxwellTransition n α)^2
    maxwellTransitionRadius n α - (b*m+3*b*m^2/8) ∈ Icc (-256*b^3*m^4) (6*b*m^3) := by
  intro b m
  have hk := (maxwell_transition_spec n ha).1
  have h := (ray_cusp_physical_moments n hk small).2
  rw [ray_cusp_radius_twice_drift n ha]
  dsimp only [b,m]
  constructor <;> linarith only [h.1,h.2]
end JacobiConcrete
