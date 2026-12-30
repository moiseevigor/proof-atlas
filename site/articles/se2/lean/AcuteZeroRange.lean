import SE2Conjugate.AcuteZeroLimit
import SE2Conjugate.AcuteDriftContinuous

noncomputable section
namespace SE2Inverse.AcuteDrift
open Real Set Filter Topology

theorem acute_zero_range {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    BijOn (level 0 r) (Ioo r 1) (Ioo 0 (sqrt (1-r)*(artanh (sqrt r)-sqrt r))) := by
  have lower : Tendsto (level 0 r) (𝓝[>] r) (𝓝 0) := by
    simpa [level] using (acute_level_continuous 0 (r:=r) hr).continuousWithinAt (s:=Ioi r) |>.tendsto
  have upper := acute_zero_limit hr
  have mono := acute_level_strictMono 0 hr
  refine ⟨?_,mono.injOn,?_⟩
  · intro m hm
    obtain ⟨a,ra,am⟩ := exists_between hm.1
    obtain ⟨b,mb,b1⟩ := exists_between hm.2
    have ha : a∈Ioo r 1 := ⟨ra,am.trans hm.2⟩
    have hb : b∈Ioo r 1 := ⟨hm.1.trans mb,b1⟩
    constructor
    · apply lt_of_le_of_lt _ (mono ha hm am)
      apply le_of_tendsto lower
      filter_upwards [Ioo_mem_nhdsGT ra] with x hx
      exact mono.monotoneOn ⟨hx.1,hx.2.trans ha.2⟩ ha hx.2.le
    · apply lt_of_lt_of_le (mono hm hb mb)
      apply ge_of_tendsto upper
      filter_upwards [Ioo_mem_nhdsLT b1] with x hx
      exact mono.monotoneOn hb ⟨hb.1.trans hx.1,hx.2⟩ hx.1.le
  · apply isPreconnected_Ioo.intermediate_value_Ioo (le_principal_iff.mpr (Ioo_mem_nhdsGT hr.2))
      (le_principal_iff.mpr (Ioo_mem_nhdsLT hr.2)) _ lower upper
    exact fun m hm => (acute_level_continuous 0 ⟨hr.1.trans hm.1,hm.2⟩).continuousWithinAt

end SE2Inverse.AcuteDrift
