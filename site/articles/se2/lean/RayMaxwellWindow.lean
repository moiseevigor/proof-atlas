import SE2Conjugate.MaxwellJoin

noncomputable section
namespace JacobiConcrete
open Set Real

/-- Sources in the open short branch and its join arrive before the first
Maxwell time. Every positive-time source in a later physical period
arrives strictly after it, irrespective of its initial phase. -/
theorem ray_short_and_later_times {k s : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (hsk : s ≤ k) :
    let J := core k hk.1 hk.2
    let u := Seam.quarterPhase s k
    let T := 2*k*J.toJacobiFull.toJacobiPeriodic.pM 0
    J.seamTime (2*J.K-u) 0 < T ∧
    (s=k → J.seamTime u 0 < T) ∧
    ∀ t : ℝ, 0 < t → 1 ≤ J.periodCount t → T < t := by
  intro J u T
  have band := (J.toJacobiFull.toJacobiPeriodic.pM_spec 0).1
  norm_num [Set.mem_Ioo] at band
  change J.K < J.toJacobiFull.toJacobiPeriodic.pM 0 ∧ J.toJacobiFull.toJacobiPeriodic.pM 0 < 2*J.K at band
  obtain ⟨quart,_,atJoin⟩ := Seam.quarter_spec hk hs hsk
  have small : J.seamTime (2*J.K-u) 0 < T := by
    simp only [JacobiCore.seamTime, Nat.cast_zero, zero_mul, add_zero]
    change k*(4*J.K-2*(2*J.K-u)) < 2*k*_
    rw [show k*(4*J.K-2*(2*J.K-u))=2*k*u by ring]
    exact mul_lt_mul_of_pos_left (quart.2.trans_lt band.1) (by linarith [hk.1])
  refine ⟨small,fun eq => ?_,fun t ht later => ?_⟩
  · have join : u=J.K := atJoin.mpr eq
    simpa [join, two_mul] using small
  · have period : 0<J.physicalPeriod := by
      change 0<4*(k*J.K)
      exact mul_pos (by norm_num) (mul_pos hk.1 J.K_pos)
    have one : (1:ℝ) ≤ (J.periodCount t : ℝ) := by exact_mod_cast later
    have le := one.trans (Nat.floor_le (div_nonneg ht.le period.le))
    have full := (le_div_iff₀ period).mp le
    change 1*(4*(k*J.K)) ≤ t at full
    have bound := mul_lt_mul_of_pos_left band.2 (show 0<2*k by linarith [hk.1])
    change 2*k*_ < t
    linarith

/-- In midpoint-phase coordinates, restricting all off-seam ray sources
to times through the first Maxwell time leaves precisely period zero. -/
theorem ray_off_first_window {α R : ℝ} (ha : α ∈ Ioo 0 (π/2)) (hr : 0<R) :
    let within := {z : ℝ×ℝ | ∃ (n : ℕ) (hk : z.1 ∈ Ioo (0:ℝ) 1),
      z ∈ maxwellRaySources n α R ∧
      2*z.1*(full z.1 hk.1 hk.2).toJacobiPeriodic.pM n ≤
      2*z.1*(full z.1 hk.1 hk.2).toJacobiPeriodic.pM 0}
    within = maxwellRaySources 0 α R ∧
      within.encard = if maxwellTransitionRadius 0 α < R then 2 else 0 := by
  intro within
  have eq : within = maxwellRaySources 0 α R := by
    ext z
    constructor
    · rintro ⟨n,hk,mem,le⟩
      cases n with
      | zero => exact mem
      | succ j =>
        let J := (full z.1 hk.1 hk.2).toJacobiPeriodic
        have first := (J.pM_spec 0).1.2
        have later := (J.pM_spec (j+1)).1.1
        norm_num at first
        push_cast at later
        have higher : J.pM 0 < J.pM (j+1) := by
          nlinarith [J.K_pos, mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) J.K_pos.le]
        exact ((mul_lt_mul_of_pos_left higher (show 0<2*z.1 by linarith [hk.1])).not_ge le).elim
    · intro mem
      exact ⟨0,mem.choose,mem,le_rfl⟩
  refine ⟨eq,?_⟩
  rw [eq]
  exact maxwell_ray_cell_count 0 ha hr (maxwell_transition_spec 0 ha).1 (maxwell_transition_spec 0 ha).2

end JacobiConcrete
