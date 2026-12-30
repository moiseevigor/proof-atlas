import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Linarith
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology

/-- A surjective strict derivative would map the source neighborhood
filter onto the target neighborhood filter. -/
theorem rank_obstruction_of_boundary {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {x : E} {S : Set F} (near : ∀ᶠ y in 𝓝 x, f y∈S)
    (boundary : S∉𝓝 (f x)) {L : E →L[ℝ] F} (derivative : HasStrictFDerivAt f L x) :
    L.range≠⊤ := by
  intro full
  apply boundary
  rw [←derivative.map_nhds_eq_of_surj full]
  exact near
end JacobiConcrete.HalfTurn
