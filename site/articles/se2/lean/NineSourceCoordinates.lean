import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

noncomputable section
namespace SE2Inverse.NineSource
open Real Set Filter
open scoped Topology

/-- In a neighborhood of a nonzero signed parameter the cosine branch is fixed. -/
def sourceAngle (a S : ℝ) :=
  if 0 < a then arcsin (sqrt S) else π-arcsin (sqrt S)

def sourceModulus (w a S : ℝ) := (a^2+w^2)/((1+w^2)*S)

theorem nine_angle_derivative {a S : ℝ} (pos : 0 < S) (upper : S < 1) :
    HasDerivAt (sourceAngle a)
      ((if 0 < a then 1 else -1)/(2*sqrt S*sqrt (1-S))) S := by
  have r := sqrt_pos.mpr pos
  have sq := sq_sqrt pos.le
  have small : sqrt S < 1 := by nlinarith
  have d := (hasDerivAt_arcsin (by linarith : sqrt S ≠ -1) small.ne).comp S
    (hasDerivAt_sqrt pos.ne')
  have der : HasDerivAt (fun t => arcsin (sqrt t)) (1/(2*sqrt S*sqrt (1-S))) S := by
    apply d.congr_deriv
    rw [sq]; ring
  change HasDerivAt (fun t => if 0 < a then arcsin (sqrt t) else π-arcsin (sqrt t)) _ S
  by_cases h : 0 < a
  · simpa [sourceAngle,h] using der
  · simpa [sourceAngle,h,neg_div] using der.const_sub π

/-- Partial derivatives in the manuscript coordinate order (a,S). The cosine
branch is locally constant in a, so the off-diagonal term drops out. -/
theorem nine_source_coordinate_det (w : ℝ) {a S : ℝ} (hn : a ≠ 0)
    (pos : 0 < S) (upper : S < 1) :
    let det := deriv (fun u => sourceModulus w u S) a * deriv (sourceAngle a) S -
      deriv (sourceModulus w a) S * deriv (fun u => sourceAngle u S) a
    det = |a| / ((1+w^2)*S*sqrt S*sqrt (1-S)) ∧ 0 < det := by
  intro det
  have factor : 0 < 1+w^2 := by positivity
  have r := sqrt_pos.mpr pos
  have c := sqrt_pos.mpr (sub_pos.mpr upper)
  have dm : deriv (fun u => sourceModulus w u S) a = 2*a/((1+w^2)*S) := by
    simp [sourceModulus]
  have constant : deriv (fun u => sourceAngle u S) a = 0 := by
    apply HasDerivAt.deriv
    rcases lt_or_gt_of_ne hn with h | h
    · apply (hasDerivAt_const a (π-arcsin (sqrt S))).congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds h] with u hu
      simp [sourceAngle,hu.not_gt]
    · apply (hasDerivAt_const a (arcsin (sqrt S))).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds h] with u hu
      simp [sourceAngle,hu]
  have angle := (nine_angle_derivative (a:=a) pos upper).deriv
  have eq : det = |a| / ((1+w^2)*S*sqrt S*sqrt (1-S)) := by
    dsimp only [det]; rw [dm,constant,angle,mul_zero,sub_zero]
    rcases lt_or_gt_of_ne hn with h | h
    · rw [if_neg h.not_gt,abs_of_neg h]; field_simp [factor.ne',pos.ne',r.ne',c.ne']
    · rw [if_pos h,abs_of_pos h]; field_simp [factor.ne',pos.ne',r.ne',c.ne']
  exact ⟨eq,eq.symm ▸ div_pos (abs_pos.mpr hn) (by positivity)⟩

end SE2Inverse.NineSource
