import SE2Conjugate.AngularPeriodNeighborhood
import SE2Conjugate.AngularImageBoundary

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology

/-- The physical time chart agrees with the actual half-angle endpoint on
the open modulus interval. -/
def timeEndpoint (s : ℝ) (x : TimeSource) : (ℝ×ℝ)×ℝ :=
  if hk : x.1.1∈Ioo (0:ℝ) 1 then (core x.1.1 hk.1 hk.2).halfAngleTarget s x.1.2 x.2 else 0

theorem time_endpoint_near_image {x : TimeSource} (hk : x.1.1∈Ioo (0:ℝ) 1) (ht : 0<x.2)
    (s : ℝ) (heading : ((core x.1.1 hk.1 hk.2).halfAngleTarget s x.1.2 x.2).2≠0) :
    ∀ᶠ y in 𝓝 x, timeEndpoint s y∈periodImage ((core x.1.1 hk.1 hk.2).periodCount x.2) s := by
  filter_upwards [period_cell_neighborhood hk ht s heading] with y H
  obtain ⟨hy,pos,per⟩ := H
  exact ⟨_,hy,_,_,pos,per,by rw [timeEndpoint,dif_pos hy]⟩
end JacobiConcrete.HalfTurn
