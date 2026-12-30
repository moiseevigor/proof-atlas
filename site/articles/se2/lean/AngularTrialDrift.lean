import SE2Conjugate.AngularTrialCoordinates
import SE2Conjugate.CompleteQuarterLimit
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology SE2Inverse.PairOrder
def trialQ (n : ℕ) (e : ℝ) := periodDrift n (sqrt (trialMod e)) (trialAngle e)

theorem angular_trial_drift_bounds (n : ℕ) {e : ℝ} (he : e∈Ioo (0:ℝ) 1) :
    let Q := arcDrift (sqrt (trialMod e)) (π/2)
    2*(n:ℝ)*Q≤trialQ n e ∧ trialQ n e≤(2*n+1)*Q := by
  intro Q
  obtain ⟨ha,_,_,hm⟩ := angular_trial_angles he
  have hk : sqrt (trialMod e)∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩
  have mono := arc_drift_angle_mono hk
  have low := mono ha.1.le
  rw [arcDrift,firstIntegral_zero,secondIntegral_zero,sub_zero] at low
  have hi := mono ha.2.le
  change _≤2*(n:ℝ)*Q+_ ∧ 2*(n:ℝ)*Q+_≤_
  dsimp only [Q]
  constructor <;> linarith only [low,hi]

theorem angular_trial_drift_limits {n : ℕ} (hn : 0<n)
    (tiny : Tendsto (fun e => e*arcDrift (sqrt (trialMod e)) (π/2)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (trialQ n) (𝓝[>] 0) atTop ∧ Tendsto (fun e => e*trialQ n e) (𝓝[>] 0) (𝓝 0) := by
  have modlim : Tendsto trialMod (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have C : Continuous trialMod := by unfold trialMod;fun_prop
      simpa [trialMod] using C.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi 0) |>.tendsto
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he using (angular_trial_angles he).2.2.2.2
  have gap : Tendsto (fun e => arcDrift (sqrt (trialMod e)) (π/2)) (𝓝[>] 0) atTop :=
    SE2Inverse.ComplementDrift.complete_quarter_limit.comp modlim
  have npos : 0<2*(n:ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hn)
  constructor
  · apply tendsto_atTop_mono' _ _ (gap.const_mul_atTop npos)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he using (angular_trial_drift_bounds n he).1
  · have L := (tendsto_const_nhds (x:=2*(n:ℝ))).mul tiny
    have H := (tendsto_const_nhds (x:=2*(n:ℝ)+1)).mul tiny
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using L) (by simpa using H)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (angular_trial_drift_bounds n he).1 he.1.le
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (angular_trial_drift_bounds n he).2 he.1.le
end JacobiConcrete.HalfTurn
