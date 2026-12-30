import SE2Conjugate.AngularThresholdRectangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set
open scoped ContDiff

/-- Admissibility places the two square roots and the inverse sine on
their smooth branches, including at the edges of the closed rectangle. -/
theorem threshold_source_smooth {x : ℝ × ℝ} (mem : x ∈ thresholdRectangle) :
    ContDiffAt ℝ ∞ thresholdSource x := by
  let m := fun p : ℝ×ℝ => 1-16/25*exp (-p.1)
  let r := fun p : ℝ×ℝ => 9/25+(m p-9/25)*sin (π/2*p.2)^2
  obtain ⟨hk,ha,_⟩ := angular_domain_bounds (by norm_num : (0:ℝ)<3/4) (threshold_rectangle_admissible mem)
  change 0<sqrt (m x) ∧ sqrt (m x)<1 at hk
  change 0<arcsin (sqrt (r x/m x)) ∧ arcsin (sqrt (r x/m x))<π/2 at ha
  have mp := (sqrt_pos.mp hk.1).ne'
  have sp := arcsin_pos.mp ha.1
  have den := (sqrt_pos.mp sp).ne'
  have l : sqrt (r x/m x) ≠ -1 := by linarith
  have h := (arcsin_lt_pi_div_two.mp ha.2).ne
  have cm : ContDiffAt ℝ ∞ m x := by dsimp [m]; fun_prop
  have cr : ContDiffAt ℝ ∞ r x := by dsimp only [r]; fun_prop
  have angle := (contDiffAt_arcsin (n:=∞) l h).comp (f:=fun y => sqrt (r y/m y)) x ((cr.div cm mp).sqrt den)
  exact cm.prodMk angle

end JacobiConcrete.HalfTurn
