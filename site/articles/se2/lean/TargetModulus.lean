import SE2Conjugate.SignedBranchChart
import SE2Conjugate.PairAmplitudeOrder

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set PairOrder

def targetModulus (V w a u : ℝ) := cutoff w a / sigma u V a
def gapFactor (V w a : ℝ) := cutoff w a * (V-a)^2 * (1-a^2)/a^2

theorem target_modulus_gap {V w a : ℝ} (hv : 1<V) (ha : |a|<1) (an : a≠0) (u : ℝ) :
    targetModulus V w a u - cutoff w a = gapFactor V w a / (u^2+(V-a)^2) := by
  have v : 0<V-a := by linarith [(abs_lt.mp ha).2]
  have den : 0<u^2+(V-a)^2 := by positivity
  have den' : 0<u^2*a^2+(V-a)^2 := by positivity
  unfold targetModulus sigma gapFactor
  field_simp [an,den.ne',den'.ne']
  ring

theorem gap_factor_positive {V w a : ℝ} (hv : 1<V) (hw : 0<w) (ha : |a|<1) (an : a≠0) :
    0<gapFactor V w a := by
  have v : 0<V-a := by linarith [(abs_lt.mp ha).2]
  have A := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one a).mpr ha)
  exact div_pos (mul_pos (mul_pos (cutoff_bounds hw ha).1 (sq_pos_of_pos v)) A) (sq_pos_of_ne_zero an)

theorem target_modulus_rate {V w a u : ℝ} (hv : 1<V) (hw : 0<w)
    (ha : |a|<1) (an : a≠0) (hu : 0<u) :
    ∃ d<0, HasDerivAt (targetModulus V w a) d u := by
  have v : 0<V-a := by linarith [(abs_lt.mp ha).2]
  have den : 0<u^2+(V-a)^2 := by positivity
  have X := (((hasDerivAt_id' u).pow 2).add_const ((V-a)^2))
  have D := (((hasDerivAt_const u (gapFactor V w a)).div X den.ne').const_add (cutoff w a))
  have fac := gap_factor_positive hv hw ha an
  refine ⟨_,?_,D.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)⟩
  · dsimp
    exact div_neg_of_neg_of_pos (by nlinarith [mul_pos fac hu]) (sq_pos_of_pos den)
  · change targetModulus V w a z = cutoff w a + gapFactor V w a/(z^2+(V-a)^2)
    linarith only [target_modulus_gap (w:=w) hv ha an z]

end SE2Inverse.SignedBranch
