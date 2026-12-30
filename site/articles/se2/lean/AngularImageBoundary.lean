import SE2Conjugate.AngularRayPeriodPredicate
import SE2Conjugate.RayBoundaryCalculus

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology

/-- All actual endpoints in a single rotating sign chart and period. -/
def periodImage (n : ℕ) (s : ℝ) : Set ((ℝ×ℝ)×ℝ) :=
  {y | ∃ k : ℝ, ∃ hk : k∈Ioo (0:ℝ) 1, ∃ ψ t : ℝ, 0<t ∧
    (core k hk.1 hk.2).periodCount t=n ∧ (core k hk.1 hk.2).halfAngleTarget s ψ t=y}

theorem period_image_boundary_of_lower {n : ℕ} {β w R su sv sw : ℝ} (hr : 0<R)
    (lower : ∀ b<β, (∃ k : ℝ, ∃ hk : k∈Ioo (0:ℝ) 1, ∃ ψ t R : ℝ, 0<t ∧ 0<R ∧
      (core k hk.1 hk.2).periodCount t=n ∧
      (core k hk.1 hk.2).halfAngleTarget su ψ t=((su*(b*R),sv*R),sw*w)) → β≤b) :
    periodImage n su ∉ 𝓝 ((su*(β*R),sv*R),sw*w) := by
  apply ray_boundary_not_neighborhood
  rintro b before ⟨k,hk,ψ,t,ht,per,ray⟩
  exact before.not_ge (lower b before ⟨k,hk,ψ,t,R,ht,hr,per,ray⟩)

end JacobiConcrete.HalfTurn
