import SE2Conjugate.AngularTrialSlope
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology SE2Inverse.PairOrder

theorem angular_trial_limit_of_gap {n : ℕ} (hn : 0<n) {w : ℝ} (hw : 0<w)
    (tiny : Tendsto (fun e => e*arcDrift (sqrt (trialMod e)) (π/2)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e => trialQ n e*(trialSlope n w e/w-1)) (𝓝[>] 0) (𝓝 (-1)) := by
  obtain ⟨large,small⟩ := angular_trial_drift_limits hn tiny
  obtain ⟨off,_,coeff⟩ := angular_trial_factors_limit hw
  have prod := small.mul coeff
  have lead : Tendsto (fun e => trialQ n e*(trialG w e/w-1)) (𝓝[>] 0) (𝓝 0) := by
    apply (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa only [zero_mul] using prod).congr'
    filter_upwards [self_mem_nhdsWithin] with e (ep : 0<e)
    field_simp [ep.ne']
  have correction := off.div_atTop large
  have result := (lead.sub off).div ((tendsto_const_nhds (x:=(1:ℝ))).add correction)
    (show (1:ℝ)+0≠0 by norm_num)
  apply (show Tendsto _ _ (𝓝 (-1:ℝ)) by simpa using result).congr'
  filter_upwards [angular_trial_slope_formula n hw,large.eventually_gt_atTop 0,off.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with e formula qpos apos
  change (trialQ n e*(trialG w e/w-1)-trialOffset e)/(1+trialOffset e/trialQ n e)=_
  rw [formula]
  field_simp [hw.ne',qpos.ne',(add_pos qpos apos).ne']
  ring

theorem angular_trial_below_of_limit {n : ℕ} {w : ℝ} (hw : 0<w)
    (large : Tendsto (trialQ n) (𝓝[>] 0) atTop)
    (lim : Tendsto (fun e => trialQ n e*(trialSlope n w e/w-1)) (𝓝[>] 0) (𝓝 (-1))) :
    ∃ p ∈ angularDomain w, angularSlope n (sqrt p.1) p.2 w<w := by
  have near := (angular_trial_domain hw).and ((large.eventually_gt_atTop 0).and
    (lim.eventually (gt_mem_nhds (by norm_num : (-1:ℝ)<0))))
  obtain ⟨e,⟨dom,_⟩,pos,neg⟩ := near.exists
  have sign := neg_of_mul_neg_right neg pos.le
  exact ⟨angularTrialPoint e,dom,(div_lt_one hw).mp (sub_neg.mp sign)⟩
end JacobiConcrete.HalfTurn
