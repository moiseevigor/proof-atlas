import SE2Conjugate.SignedLevelModel
import Mathlib.Analysis.Calculus.Deriv.Abs

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set
open scoped ContDiff

def cutoff (w a : ℝ) := (a^2+w^2)/(1+w^2)
def required (V w a : ℝ) := (V-a)/|a| *sqrt (cutoff w a*(1-cutoff w a))
def axial (V w a m : ℝ) := (V-a)/|a| *sqrt ((cutoff w a-m*a^2)/(m-cutoff w a))

theorem cutoff_bounds {w a : ℝ} (hw : 0<w) (ha : |a|<1) :
    0<cutoff w a ∧ cutoff w a<1 ∧ a^2<cutoff w a := by
  have sq := (sq_lt_one_iff_abs_lt_one a).mpr ha
  have den : 0<1+w^2 := by positivity
  unfold cutoff
  refine ⟨div_pos (by positivity) den,(div_lt_one den).mpr (by linarith), (lt_div_iff₀ den).mpr ?_⟩
  nlinarith [mul_pos (sub_pos.mpr sq) (sq_pos_of_pos hw)]

private theorem abs_analytic {a : ℝ} (an : a≠0) : ContDiffAt ℝ ω (fun x : ℝ => |x|) a := by
  rcases lt_or_gt_of_ne an with h|h
  · apply (contDiffAt_id.neg : ContDiffAt ℝ ω (fun x : ℝ => -x) a).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz using abs_of_neg hz
  · apply (contDiffAt_id : ContDiffAt ℝ ω id a).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz using abs_of_pos hz

theorem branch_inputs {w V a : ℝ} (hw : 0<w) (hv : 1<V) (ha : |a|<1) (an : a≠0) :
    0<required V w a ∧ ContDiffAt ℝ ω (fun x => (cutoff w x,required V w x)) a := by
  obtain ⟨lo,hi,_⟩ := cutoff_bounds hw ha
  have v : 0<V-a := by linarith [(abs_lt.mp ha).2]
  have C : ContDiffAt ℝ ω (cutoff w) a := by unfold cutoff; fun_prop
  have B : ContDiffAt ℝ ω (fun x => (V-x)/|x|) a :=
    (contDiffAt_const.sub contDiffAt_id).div (abs_analytic an) (abs_ne_zero.mpr an)
  have P := mul_pos lo (sub_pos.mpr hi)
  exact ⟨mul_pos (div_pos v (abs_pos.mpr an)) (sqrt_pos.mpr P),
    C.prodMk (B.mul ((C.mul (contDiffAt_const.sub C)).sqrt P.ne'))⟩

theorem axial_analytic {w V a m : ℝ} (hw : 0<w) (ha : |a|<1) (an : a≠0)
    (hm : m∈Ioo (cutoff w a) 1) :
    ContDiffAt ℝ ω (fun p : ℝ×ℝ => axial V w p.1 p.2) (a,m) := by
  have C : ContDiffAt ℝ ω (fun p : ℝ×ℝ => cutoff w p.1) (a,m) := by unfold cutoff; fun_prop
  have B := (abs_analytic an).comp (a,m) (contDiffAt_fst (𝕜:=ℝ))
  have gap := sub_pos.mpr hm.1
  have num : 0<cutoff w a-m*a^2 := by
    linarith [(cutoff_bounds hw ha).2.2,mul_le_mul_of_nonneg_right hm.2.le (sq_nonneg a)]
  exact ((contDiffAt_const.sub contDiffAt_fst).div B (abs_ne_zero.mpr an)).mul
    (((C.sub (contDiffAt_snd.mul (contDiffAt_fst.pow 2))).div (contDiffAt_snd.sub C) gap.ne').sqrt (div_pos num gap).ne')

end SE2Inverse.SignedBranch
