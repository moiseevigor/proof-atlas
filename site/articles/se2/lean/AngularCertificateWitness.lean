import SE2Conjugate.AngularThresholdHierarchy
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- Exact rational squared modulus and amplitude used for the upper witness. -/
def certificateWitness : ℝ×ℝ :=
  (999956771591962/10^15,1469648769750615/10^15)

/-- The printed source lies strictly inside the domain. The elementary
comparison a > π/4 leaves ample margin at its lower angular boundary. -/
theorem certificate_witness_admissible : certificateWitness∈angularDomain (3/4) := by
  let m := certificateWitness.1
  let a := certificateWitness.2
  have mp : 0<m := by norm_num [m,certificateWitness]
  have low : (3/4:ℝ)^2/(1+(3/4:ℝ)^2)<m := by norm_num [m,certificateWitness]
  have top : m<1 := by norm_num [m,certificateWitness]
  have upper : a<π/2 := by dsimp [a,certificateWitness];linarith only [pi_gt_three]
  have quarter : π/4<a := by dsimp [a,certificateWitness];linarith only [pi_lt_four]
  have small : sqrt (((3/4:ℝ)^2/(1+(3/4:ℝ)^2))/m)<sin (π/4) := by
    rw [sin_pi_div_four]
    apply (sqrt_lt' (by positivity)).mpr
    rw [div_pow (sqrt 2) 2,sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num [m,certificateWitness]
  have inc := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [pi_pos] : -(π/2)≤π/4) upper.le quarter
  exact ⟨low,top,(arcsin_lt_iff_lt_sin' (show a∈Ioc (-(π/2)) (π/2) from ⟨by linarith only [quarter,pi_pos],upper.le⟩)).mpr (small.trans inc),upper⟩

/-- A strict upper estimate for the explicit witness bounds the global minimum. -/
theorem certificate_upper_of_witness {b : ℝ}
    (upper : angularSlope 1 (sqrt certificateWitness.1) certificateWitness.2 (3/4)<b) :
    angularThreshold 1 (3/4)<b :=
  ((angular_threshold_least Nat.zero_lt_one (by norm_num : (0:ℝ)<3/4)).2.2
    certificateWitness certificate_witness_admissible).trans_lt upper
end JacobiConcrete.HalfTurn
