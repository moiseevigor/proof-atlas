import SE2Conjugate.AcuteDriftContinuous


noncomputable section
namespace SE2Inverse.AcuteDrift
open Real Set Filter Topology JacobiConcrete PairOrder

theorem acute_range_of_quarter_limit (gap : Tendsto (fun m => arcDrift (sqrt m) (π/2)) (𝓝[<] (1:ℝ)) atTop) (n : ℕ) (hn : 0<n) {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    BijOn (level n r) (Ioo r 1) (Ioi 0) := by
  have lower : Tendsto (level n r) (𝓝[>] r) (𝓝 0) := by
    simpa [level] using (acute_level_continuous n (r:=r) hr).continuousWithinAt (s:=Ioi r) |>.tendsto
  have weight := continuous_sqrt.continuousAt.comp
    (continuousAt_id.sub (continuousAt_const (y:=r)) : ContinuousAt (fun z : ℝ => z-r) 1)
  have bound := Filter.Tendsto.pos_mul_atTop (sqrt_pos.mpr (sub_pos.mpr hr.2))
    (weight.continuousWithinAt (s:=Iio 1) |>.tendsto) gap
  have upper : Tendsto (level n r) (𝓝[<] 1) atTop := by
    apply tendsto_atTop_mono' _ _ bound
    filter_upwards [Ioo_mem_nhdsLT hr.2] with m hm
    have h := quarter_lower (r:=r) n hn (show m∈Ioo (0:ℝ) 1 from ⟨hr.1.trans hm.1,hm.2⟩)
    exact mul_le_mul_of_nonneg_left h (sqrt_nonneg (m-r))
  refine ⟨?_,(acute_level_strictMono n hr).injOn,?_⟩
  · intro m hm
    have M : m∈Ioo (0:ℝ) 1 := ⟨hr.1.trans hm.1,hm.2⟩
    exact mul_pos (sqrt_pos.mpr (sub_pos.mpr hm.1)) ((ComplementDrift.quarter_pos (ComplementDrift.modulus M)).trans_le (quarter_lower (r:=r) n hn M))
  · apply isPreconnected_Ioo.intermediate_value_Ioi (le_principal_iff.mpr (Ioo_mem_nhdsGT hr.2))
      (le_principal_iff.mpr (Ioo_mem_nhdsLT hr.2)) _ lower upper
    exact fun m hm => (acute_level_continuous n ⟨hr.1.trans hm.1,hm.2⟩).continuousWithinAt

end SE2Inverse.AcuteDrift
