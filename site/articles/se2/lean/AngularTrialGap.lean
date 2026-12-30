import SE2Conjugate.FixedCellExponent

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology SE2Inverse.Boundary JacobiConcrete.Seam

theorem angular_trial_modulus_limit :
    Tendsto (fun e : ℝ => 1-e^2) (𝓝[>] 0) (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have H := (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi (0:ℝ)))).pow 2)
    simpa using H
  · filter_upwards [self_mem_nhdsWithin] with e (he : 0<e)
    exact sub_lt_self _ (sq_pos_of_pos he)

theorem angular_trial_scaled_gap :
    Tendsto (fun e : ℝ => e*(K (sqrt (1-e^2))-Floquet.E (sqrt (1-e^2)))) (𝓝[>] 0) (𝓝 0) := by
  have id0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have rem := id0.mul (drift_endpoint_limit.comp angular_trial_modulus_limit)
  have lg : Tendsto (fun e : ℝ => e*log e) (𝓝[>] 0) (𝓝 0) := by
    simpa only [rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
  have H := (rem.div_const 4).sub lg
  apply (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa only [zero_mul,zero_div,sub_zero] using H).congr'
  filter_upwards with e
  change e*(4*(K _-Floquet.E _)+2*log (1-(1-e^2)))/4-e*log e=_
  rw [sub_sub_cancel,log_pow]
  ring
end JacobiConcrete.HalfTurn
