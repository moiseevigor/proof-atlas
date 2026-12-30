import SE2Conjugate.AngularTrialLimit
import SE2Conjugate.AngularTrialGap
import SE2Conjugate.AngularCompactSublevel

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology SE2Inverse.PairOrder

theorem angular_trial_deficit_limit {n : ℕ} (hn : 0<n) {w : ℝ} (hw : 0<w) :
    Tendsto (fun e => trialQ n e*(trialSlope n w e/w-1)) (𝓝[>] 0) (𝓝 (-1)) :=
  angular_trial_limit_of_gap hn hw angular_trial_scaled_gap

theorem angular_threshold_attained {n : ℕ} (hn : 0<n) {w : ℝ} (hw : 0<w) :
    ∃ x ∈ angularDomain w, angularSlope n (sqrt x.1) x.2 w<w ∧
      IsMinOn (fun y : ℝ × ℝ => angularSlope n (sqrt y.1) y.2 w) (angularDomain w) x := by
  obtain ⟨p,hp,H⟩ := angular_trial_below_of_limit hw
    (angular_trial_drift_limits hn angular_trial_scaled_gap).1 (angular_trial_deficit_limit hn hw)
  exact angular_minimum_of_trial hw hn hp H
end JacobiConcrete.HalfTurn
