import SE2Conjugate.FoldMomentumLevel
import SE2Conjugate.FoldWindowTimeOrder
noncomputable section
namespace SE2Inverse
open Real Set Filter
open scoped Topology
/-- On a regular fixed-V graph, the certificate determinant sign suffices
for strict ordering of the two clocks once the slope lies below its
endpoint level and the clock satisfies physical first variation there. -/
theorem fold_momentum_clock_order {V P : ℝ×ℝ → ℝ} {x T f : ℝ → ℝ} {L R b v w : ℝ}
    (ordered : L<R) (positive : 0<v) (left : f L=b) (right : f R=b)
    (below : ∀ s ∈ Ioo L R, f s<b)
    (ct : ContinuousOn T (Icc L R)) (cf : ContinuousOn f (Icc L R))
    (cp : ContinuousOn (fun s => P (x s,s)) (Icc L R))
    (smooth : ∀ s ∈ Ioo L R, DifferentiableAt ℝ f s)
    (level : ∀ s ∈ Ioo L R, V (x s,s)=v)
    (regular : ∀ s ∈ Ioo L R, let p := (x s,s)
      DifferentiableAt ℝ x s ∧ DifferentiableAt ℝ V p ∧ DifferentiableAt ℝ P p ∧ 0<P p ∧
      0<fderiv ℝ V p (1,0) ∧ 0<fderiv ℝ V p (1,0)*fderiv ℝ P p (0,1)-fderiv ℝ V p (0,1)*fderiv ℝ P p (1,0))
    (variation : ∀ s ∈ Ioo L R, HasDerivAt T (v*(2*sqrt (P (x s,s))/(1+w^2))*deriv f s) s) :
    T L<T R := by
  apply fold_window_time_order ordered positive left right below ct cf
    ((continuousOn_const.mul cp.sqrt).div_const _) variation smooth
  intro s mem
  obtain ⟨dx,dv,dp,ps,vx,det⟩ := regular s mem
  have eq : ∀ᶠ t in 𝓝 s, V (x t,t)=V (x s,s) := by
    filter_upwards [Ioo_mem_nhds mem.1 mem.2] with t ht
    exact (level t ht).trans (level s mem).symm
  have rate := fold_momentum_level (w:=w) dx eq dv dp ps vx
  refine ⟨rate.differentiableAt,?_⟩
  change 0<deriv (fun t => 2*sqrt (P (x t,t))/(1+w^2)) s
  rw [rate.deriv]
  exact div_pos det (mul_pos (mul_pos (by positivity) (sqrt_pos.mpr ps)) vx)
end SE2Inverse
