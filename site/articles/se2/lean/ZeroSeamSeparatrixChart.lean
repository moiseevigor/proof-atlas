import SE2Conjugate.SeparatrixSource
import SE2Conjugate.SeparatrixCurvature

namespace SE2Inverse.Separatrix
open Real

/-- At every positive half-time the signed separatrix endpoint equations
give a nonzero first spatial coordinate, for every midpoint and both signs. -/
theorem separatrix_chart_nonzero_u {s : Source} {U V W : ℝ} (hit : s.reaches U V W) : U≠0 := by
  obtain ⟨_,sign,hp,u,_,_⟩ := hit
  have num : sinh s.p<s.p*cosh s.p := by
    linarith only [hyperbolic_deficit_pos hp,self_lt_sinh_iff.mpr hp]
  have lt : tanh s.p<s.p := by
    rw [tanh_eq_sinh_div_cosh]; exact (div_lt_iff₀ (cosh_pos _)).mpr num
  have sn : s.s₂≠0 := by intro zero;rw [zero] at sign;norm_num at sign
  rw [u]
  exact div_ne_zero (mul_ne_zero sn (mul_pos (sub_pos.mpr lt) (cosh_pos _)).ne') (cosh_pos _).ne'

end SE2Inverse.Separatrix
