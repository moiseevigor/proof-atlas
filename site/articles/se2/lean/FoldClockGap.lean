import SE2Conjugate.FoldClockBranch
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter
open scoped Topology
/-- On two differentiable physical branches of the same ray with fixed
V=v and U=bv, the slope derivative of their clock gap is v times the
difference of the physical momenta. -/
theorem fold_clock_gap_rate (n : ℕ) {w v b : ℝ} (L R : ℝ → ℝ×ℝ)
    (regular : ∀ p ∈ ({L,R} : Set (ℝ → ℝ×ℝ)), (p b).1∈Ioo (0:ℝ) 1 ∧ sin (p b).2≠0 ∧
      0<sliceZ (p b).1 (p b).2 w ∧ DifferentiableAt ℝ p b ∧
      ∀ᶠ t in 𝓝 b, foldPhysicalU n w (p t)=v*t ∧ foldPhysicalV n w (p t)=v) :
    HasDerivAt (fun t => foldPhysicalClock n (R t)-foldPhysicalClock n (L t))
      (v*(foldPhysicalMomentum w (R b)-foldPhysicalMomentum w (L b))) b := by
  have rate (p) (hp : p∈({L,R} : Set (ℝ → ℝ×ℝ))) := by
    obtain ⟨hk,hs,hz,d,ray⟩ := regular p hp
    exact fold_branch_clock_rate n hk hs hz d (ray.mono fun _ h => h.2)
      (((hasDerivAt_id' b).const_mul v).congr_of_eventuallyEq (ray.mono fun _ h => h.1))
  apply ((rate R (by simp)).sub (rate L (by simp))).congr_deriv
  ring

/-- The gap is strictly increasing on any interval of regular branch pairs
where the right source has larger momentum. -/
theorem fold_clock_gap_strictMono (n : ℕ) {w v : ℝ} (hv : 0<v) {I : Set ℝ} (cv : Convex ℝ I)
    (L R : ℝ → ℝ×ℝ)
    (continuous : ContinuousOn (fun t => foldPhysicalClock n (R t)-foldPhysicalClock n (L t)) I)
    (regular : ∀ b∈interior I, ∀ p ∈ ({L,R} : Set (ℝ → ℝ×ℝ)), (p b).1∈Ioo (0:ℝ) 1 ∧
      sin (p b).2≠0 ∧ 0<sliceZ (p b).1 (p b).2 w ∧ DifferentiableAt ℝ p b ∧
      ∀ᶠ t in 𝓝 b, foldPhysicalU n w (p t)=v*t ∧ foldPhysicalV n w (p t)=v)
    (momentum : ∀ b∈interior I, foldPhysicalMomentum w (L b)<foldPhysicalMomentum w (R b)) :
    StrictMonoOn (fun t => foldPhysicalClock n (R t)-foldPhysicalClock n (L t)) I := by
  apply strictMonoOn_of_deriv_pos cv continuous
  intro b mem
  rw [(fold_clock_gap_rate n L R (regular b mem)).deriv]
  exact mul_pos hv (sub_pos.mpr (momentum b mem))
end JacobiConcrete.HalfTurn
