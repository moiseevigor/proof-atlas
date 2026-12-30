import SE2Conjugate.SeamConvexity

noncomputable section
namespace SE2Inverse.WeightedDrift
open Real Set JacobiConcrete

def quarter (m : ℝ) := K (sqrt m)-Floquet.E (sqrt m)

theorem quarter_rate_positive {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    ∃ d>0, HasDerivAt quarter d m := by
  have E := completeSecond_ge_one (show sqrt m∈Ioo (0:ℝ) 1 from
    ⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩)
  change 1 ≤ Floquet.E (sqrt m) at E
  refine ⟨(2*Floquet.E (sqrt m)/(1-m))/4,div_pos (div_pos (mul_pos (by norm_num) (by linarith : 0<Floquet.E (sqrt m)))
    (sub_pos.mpr hm.2)) (by norm_num : (0:ℝ)<4),?_⟩
  apply ((Seam.drift_derivative hm).div_const 4).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro z
  change quarter z = 4*(K (sqrt z)-Floquet.E (sqrt z))/4
  unfold quarter
  ring

end SE2Inverse.WeightedDrift
