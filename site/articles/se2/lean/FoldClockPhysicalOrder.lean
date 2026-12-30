import SE2Conjugate.FoldClockBranch
import SE2Conjugate.FoldMomentumOrder
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter
open scoped Topology
/-- Order the physical travel times directly along a connected regular
constant-V graph using the determinant sign from the box test. -/
theorem fold_physical_clock_order (n : ℕ) {w v L R b : ℝ} {x f : ℝ → ℝ} {p : ℝ → ℝ×ℝ}
    {V P : ℝ×ℝ → ℝ}
    (ordered : L<R) (positive : 0<v) (left : f L=b) (right : f R=b)
    (below : ∀ s ∈ Ioo L R, f s<b)
    (ct : ContinuousOn (fun s => foldPhysicalClock n (p s)) (Icc L R))
    (cf : ContinuousOn f (Icc L R)) (cp : ContinuousOn (fun s => P (x s,s)) (Icc L R))
    (regular : ∀ s ∈ Ioo L R, let z := (x s,s)
      DifferentiableAt ℝ x s ∧ DifferentiableAt ℝ V z ∧ DifferentiableAt ℝ P z ∧ 0<P z ∧
      0<fderiv ℝ V z (1,0) ∧ 0<fderiv ℝ V z (1,0)*fderiv ℝ P z (0,1)-fderiv ℝ V z (0,1)*fderiv ℝ P z (1,0))
    (sources : ∀ s ∈ Ioo L R, (p s).1∈Ioo (0:ℝ) 1 ∧ sin (p s).2≠0 ∧
      0<sliceZ (p s).1 (p s).2 w ∧ DifferentiableAt ℝ p s ∧ DifferentiableAt ℝ f s)
    (target : ∀ s ∈ Ioo L R, V (x s,s)=v ∧ foldPhysicalU n w (p s)=v*f s ∧
      foldPhysicalV n w (p s)=v ∧ foldPhysicalMomentum w (p s)=2*sqrt (P (x s,s))/(1+w^2)) :
    foldPhysicalClock n (p L)<foldPhysicalClock n (p R) := by
  apply SE2Inverse.fold_momentum_clock_order ordered positive left right below ct cf cp
    (fun s mem => (sources s mem).2.2.2.2) (fun s mem => (target s mem).1) regular
  intro s mem
  obtain ⟨hk,hs,hz,d,df⟩ := sources s mem
  have h : ∀ᶠ t in 𝓝 s, t∈Ioo L R := Ioo_mem_nhds mem.1 mem.2
  have hu : ∀ᶠ t in 𝓝 s, foldPhysicalU n w (p t)=v*f t := h.mono fun t ht => (target t ht).2.1
  have hv : ∀ᶠ t in 𝓝 s, foldPhysicalV n w (p t)=v := h.mono fun t ht => (target t ht).2.2.1
  have clk := fold_branch_clock_rate n hk hs hz d hv ((df.hasDerivAt.const_mul v).congr_of_eventuallyEq hu)
  apply clk.congr_deriv
  rw [(target s mem).2.2.2];ring
end JacobiConcrete.HalfTurn
