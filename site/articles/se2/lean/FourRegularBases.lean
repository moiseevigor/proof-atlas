import SE2Conjugate.ParityRayBase

noncomputable section
namespace JacobiConcrete
open Set Real

/-- One radius in the explicit short-branch interval supplies regular
singleton fibers on all four signed rays, with a canonical initial phase. -/
theorem four_regular_ray_bases {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    ∃ R>0, R∈Ioo (2*(artanh (sin α)-sin α)) (Seam.joinRadius 0 (sin α)) ∧
      ∀ a b : Bool, let A := (if b then 1 else -1)*α; let r := (if a then 1 else -1)*R
        ∃ x : RaySource, signedRayFiber A r={x} ∧
          ¬ AmplitudeChart.StationaryVariation x.1 ![x.2.2.2,x.2.1*x.2.2.1,x.2.1] :=
  (regular_base_radius_exists ha).elim fun R ⟨rp,inside⟩ =>
    ⟨R,rp,inside,reflected_regular_base ha rp inside⟩
end JacobiConcrete
