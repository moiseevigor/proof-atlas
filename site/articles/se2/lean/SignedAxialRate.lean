import SE2Conjugate.SignedBranchChart

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set

/-- At fixed signed parameter the axial coordinate reverses modulus order.
The numerator of the derivative of the radicand simplifies to r(a²−1). -/
theorem axial_rate_negative {V w a m : ℝ} (hv : 1<V) (hw : 0<w)
    (ha : |a|<1) (an : a≠0) (hm : m∈Ioo (cutoff w a) 1) :
    deriv (axial V w a) m < 0 := by
  let r := cutoff w a
  obtain ⟨rp,_,ar⟩ := cutoff_bounds hw ha
  have sq := (sq_lt_one_iff_abs_lt_one a).mpr ha
  have gap : 0<m-r := sub_pos.mpr hm.1
  have num : 0<r-m*a^2 := by
    change 0<cutoff w a-m*a^2
    linarith [mul_le_mul_of_nonneg_right hm.2.le (sq_nonneg a)]
  have rad := div_pos num gap
  have X := hasDerivAt_id' m
  have D : HasDerivAt (fun z => (r-z*a^2)/(z-r)) (r*(a^2-1)/(m-r)^2) m := by
    apply ((((X.mul_const (a^2)).const_sub r).div (X.sub_const r) gap.ne').congr_deriv)
    ring
  have H := (D.sqrt rad.ne').const_mul ((V-a)/|a|)
  rw [show deriv (axial V w a) m = _ from H.deriv]
  have pre := div_pos (show 0<V-a by linarith [(abs_lt.mp ha).2]) (abs_pos.mpr an)
  have neg := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg rp (sub_neg.mpr sq)) (sq_pos_of_pos gap)
  exact mul_neg_of_pos_of_neg pre (div_neg_of_neg_of_pos neg (mul_pos (by norm_num) (sqrt_pos.mpr rad)))

end SE2Inverse.SignedBranch
