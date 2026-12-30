import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology

/-- A missing one-sided interval of slopes at fixed transverse scale
prevents an endpoint image from containing a target neighborhood. -/
theorem ray_boundary_not_neighborhood {S : Set ((ℝ×ℝ)×ℝ)} {β R su sv sw w : ℝ}
    (missing : ∀ b<β, ((su*(b*R),sv*R),sw*w)∉S) :
    S∉𝓝 ((su*(β*R),sv*R),sw*w) := by
  let line := fun b : ℝ => ((su*(b*R),sv*R),sw*w)
  have cont : Continuous line := by dsimp [line];fun_prop
  intro near
  have pre : line ⁻¹' S∈𝓝 β := cont.continuousAt near
  obtain ⟨δ,hd,ball⟩ := Metric.mem_nhds_iff.mp pre
  let b := β-δ/2
  have before : b<β := by dsimp [b];linarith
  have inside : b∈Metric.ball β δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr before)]
    dsimp [b];linarith
  exact missing b before (ball inside)

end JacobiConcrete.HalfTurn
