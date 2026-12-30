import SE2Conjugate.PhysicalProjectionChart
import SE2Conjugate.ProjectionRestriction

noncomputable section
namespace JacobiConcrete.ProjectionPhase
open SE2Caustic.Projection Set Real
open scoped Topology

theorem physical_restriction (A B k : ℝ) (hk : k ∈ Ioo (0:ℝ) 1)
    (hp : firstIntegral k A ∈ Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1)
    (hb : B ∈ Ioo (0:ℝ) (π/2)) (hz : constraint k hk A B = 0) :
    let p : Plane := (A,k)
    let z : Chart := (p,B)
    let j := fderiv ℝ chartJ z
    0 < j ((0,0),1) ∧ ∃ b : Plane → ℝ, b p = B ∧ ContDiffAt ℝ 1 b p ∧
      (fun q => chartJ (q,b q)) =ᶠ[nhds p] (fun _ => 0) ∧
      area (fderiv ℝ (fun q => chartU (q,b q)) p) (fderiv ℝ (fun q => chartV (q,b q)) p) =
        -ambientDet (fderiv ℝ chartU z) (fderiv ℝ chartV z) j / j ((0,0),1) := by
  intro p z j
  obtain ⟨u,v,c⟩ := physical_chart_smooth (z:=z) hk
  have slice := (c.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt B
    ((hasDerivAt_const B p).prodMk (hasDerivAt_id' B))
  have same : (fun x => chartJ (p,x)) = constraint k hk A := by
    funext x
    exact dif_pos hk
  have D := physical_phase_partial k hk A B (Ioo_subset_Icc_self hp) hb
  have col : HasDerivAt (constraint k hk A) (j ((0,0),1)) B := by
    rw [← same]
    exact slice
  have pos := (col.unique D.1).symm ▸ D.2
  exact ⟨pos, exists_graph_restriction chartU chartV chartJ p B
    (u.differentiableAt (by decide)) (v.differentiableAt (by decide)) c
    ((congrFun same B).trans hz) pos.ne'⟩

end JacobiConcrete.ProjectionPhase
