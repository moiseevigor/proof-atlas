import SE2Conjugate.ZeroSeamLimits
import SE2Conjugate.ZeroSeamRate

namespace JacobiConcrete.Winding
open Real Set Filter Topology

/-- At each positive level the zero-cell modulus exists, is unique, and
is a simple root of the actual positive-branch level equation. -/
theorem zero_seam_unique_modulus {w v : ℝ} (hw : 0<w) (hv : 0<v) :
    ∃ k∈Ioo (0:ℝ) 1, positiveSeamLevel 0 w k=v ∧
      0<deriv (positiveSeamLevel 0 w) k ∧
      ∀ l∈Ioo (0:ℝ) 1, positiveSeamLevel 0 w l=v → l=k := by
  have limits := zero_seam_level_limits hw
  have rate {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) := zero_seam_level_rate hw hk
  have cont : ContinuousOn (positiveSeamLevel 0 w) (Ioo (0:ℝ) 1) := by
    intro k hk
    obtain ⟨_,_,hd⟩ := rate hk
    exact hd.continuousAt.continuousWithinAt
  have pos {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) : 0<deriv (positiveSeamLevel 0 w) k := by
    obtain ⟨_,hp,hd⟩ := rate hk
    rwa [hd.deriv]
  have mono := strictMonoOn_of_deriv_pos (convex_Ioo (0:ℝ) 1) cont (fun k hk => pos (interior_subset hk))
  obtain ⟨k,hk,eq⟩ := isPreconnected_Ioo.intermediate_value_Ioi
    (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one))
    (le_principal_iff.mpr (Ioo_mem_nhdsLT zero_lt_one)) cont limits.1 limits.2 hv
  exact ⟨k,hk,eq,pos hk,fun l hl he => mono.injOn hl hk (he.trans eq.symm)⟩

end JacobiConcrete.Winding
