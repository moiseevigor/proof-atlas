import SE2Conjugate.ExteriorHalf
import SE2Conjugate.AngularQuarterElementary

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- At the quarter turn the gap dominates the heading times the remaining
square root. The difference of squared elementary bounds is a perfect square. -/
theorem angular_quarter_gap {m w : ℝ} (hw : 0<w)
    (floor : w^2/(1+w^2)<m) (top : m<1) :
    w*sqrt (m-w^2/(1+w^2)) < K (sqrt m)-secondIntegral (sqrt m) (π/2) := by
  have mp := (div_pos (sq_pos_of_pos hw) (by positivity : 0<1+w^2)).trans floor
  exact (angular_heading_cap hw floor top).trans_lt (exterior_quarter_gap ⟨mp,top⟩)
end JacobiConcrete.HalfTurn
