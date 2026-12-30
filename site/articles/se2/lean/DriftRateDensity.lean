import SE2Conjugate.ShortIntegral

noncomputable section
namespace SE2Inverse.WeightedDrift
open Real Set JacobiConcrete.Seam

def rateDensity (r m t : ℝ) :=
  t^2*(r-t^2)/(sqrt (m-t^2)^3 * sqrt (1-t^2))

theorem radicands {r m t : ℝ} (hr : r∈Ioo (0:ℝ) 1) (hm : r<m)
    (ht : t∈Icc 0 (sqrt r)) :
    t^2 ≤ r ∧ 0 < sqrt (m-t^2) ∧ 0 < sqrt (1-t^2) := by
  have H := sq_le_sq' (show -sqrt r ≤ t by linarith [ht.1,sqrt_nonneg r]) ht.2
  rw [sq_sqrt hr.1.le] at H
  exact ⟨H,sqrt_pos.mpr (by linarith),sqrt_pos.mpr (by linarith [hr.2])⟩

theorem density_identity {r m t : ℝ} (hr : r∈Ioo (0:ℝ) 1)
    (hm : r<m) (ht : t∈Icc 0 (sqrt r)) :
    (1/(2*sqrt (m-r)))*shortDensity m t + sqrt (m-r)*slopeDensity m t =
    (1/(2*sqrt (m-r)))*rateDensity r m t := by
  obtain ⟨_,A,B⟩ := radicands hr hm ht
  have C := sqrt_pos.mpr (sub_pos.mpr hm)
  unfold shortDensity slopeDensity rateDensity
  field_simp [A.ne',B.ne',C.ne']
  nlinarith only [sq_sqrt (sub_nonneg.mpr hm.le),
    sq_sqrt (show 0≤m-t^2 from (sqrt_pos.mp A).le),
    congrArg (fun z : ℝ => t^2*z) (sq_sqrt (sub_nonneg.mpr hm.le)),
    congrArg (fun z : ℝ => t^2*z) (sq_sqrt (sqrt_pos.mp A).le)]

end SE2Inverse.WeightedDrift
