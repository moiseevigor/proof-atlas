import SE2Conjugate.AngularTrialDrift
import SE2Conjugate.AngularTrialReduction
import SE2Conjugate.AngularSublevelDrift
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology SE2Inverse.PairOrder
def trialSlope (n : ℕ) (w e : ℝ) := angularSlope n (sqrt (trialMod e)) (trialAngle e) w

theorem angular_trial_slope_formula (n : ℕ) {w : ℝ} (hw : 0<w) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), trialSlope n w e=trialG w e*trialQ n e/(trialQ n e+trialOffset e) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,angular_trial_domain hw] with e he admiss
  obtain ⟨hk,ha,dom⟩ := angular_domain_bounds hw admiss.1
  obtain ⟨_,cs,ss,hm⟩ := angular_trial_angles he
  let k := sqrt (trialMod e)
  let A := trialAngle e
  have sp : 0<sin A := ss ▸ sqrt_pos.mpr (sub_pos.mpr he.2)
  have cp : 0<cos A := cs ▸ sqrt_pos.mpr he.1
  let z := sqrt (1-(w*speed k A/(k*sin A))^2)
  obtain ⟨zp,Dp,_⟩ := angular_denominator_bound hk ha hw dom
  have zz : 0<z := zp
  have dd : 0<sqrt (1-k^2*z^2) := Dp
  exact angular_trial_reduction he admiss.2 hk.1 sp cp (speed_pos k hk.1 hk.2 A) zz dd
    (sq_sqrt hm.1.le) (ss ▸ sq_sqrt (sub_pos.mpr he.2).le) (cs ▸ sq_sqrt he.1.le)
    (sq_sqrt (radicand_pos k hk.1 hk.2 A).le) (sq_sqrt (sqrt_pos.mp zz).le) (sq_sqrt (sqrt_pos.mp dd).le)
end JacobiConcrete.HalfTurn
