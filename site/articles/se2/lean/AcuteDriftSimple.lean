import SE2Conjugate.AcuteDriftRateProof
import SE2Conjugate.QuarterDriftRate

noncomputable section
namespace SE2Inverse.AcuteDrift
open Real Set

theorem acute_level_rate_positive (n : ℕ) {r m : ℝ} (hr : r∈Ioo (0:ℝ) 1) (hm : m∈Ioo r 1) :
    0 < deriv (level n r) m := by
  obtain ⟨q,hq,Q⟩ := WeightedDrift.quarter_rate_positive (show m∈Ioo (0:ℝ) 1 from ⟨hr.1.trans hm.1,hm.2⟩)
  exact acute_level_rate_positive_of_quarter n hr hm hq Q

end SE2Inverse.AcuteDrift
