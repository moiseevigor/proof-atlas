import SE2Conjugate.ZeroHeadingFoldGraph
import SE2Conjugate.PositiveScalarSquare

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

/-- At every complementary critical amplitude the fixed-V fiber is a graph
and its horizontal displacement is an exact positive square in a local
scalar coordinate. Its inverse is defined on a full neighborhood of zero. -/
theorem critical_fiber_square {k n : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hn : 1≤n) :
    let A := criticalAmplitude n k
    ∃ (a u v : ℝ → ℝ) (d : ℝ), a k=A ∧ 0<d ∧ u k=0 ∧
      HasStrictDerivAt u d k ∧ HasStrictDerivAt v d⁻¹ 0 ∧
      (∀ᶠ x in 𝓝 k, v (u x)=x) ∧ (∀ᶠ y in 𝓝 0, u (v y)=y) ∧
      (∀ᶠ p : ℝ×ℝ in 𝓝 (k,A), cellV n p.1 p.2=criticalTarget n k ↔ a p.1=p.2) ∧
      ∀ᶠ x in 𝓝 k, cellV n x (a x)=criticalTarget n k ∧
        cellU n x (a x)=cellU n k A+(u x)^2 := by
  intro A
  obtain ⟨a,center,ha,hU,level,graph⟩ := critical_level_analytic_graph hk hn
  let U := fun x => cellU n x (a x)
  obtain ⟨stat,curv,pos,minimum⟩ := critical_level_curvature hk hn center ha.contDiffAt level
  obtain ⟨d,u,v,dp,uk,du,dv,left,right,sq⟩ :=
    Scalar.positive_square hU stat (curv.deriv.symm ▸ pos) minimum
  refine ⟨a,u,v,d,center,dp,uk,du,dv,left,right,graph,?_⟩
  filter_upwards [level,sq] with x hx h
  exact ⟨hx,by simpa only [center] using h⟩

end SE2Inverse.ZeroHeading
