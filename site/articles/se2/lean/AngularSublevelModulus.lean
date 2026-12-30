import SE2Conjugate.AngularSublevelDrift
import SE2Conjugate.CompleteQuarterLimit
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology SE2Inverse.PairOrder

/-- A single squared-modulus ceiling works for every positive period. -/
theorem angular_sublevel_modulus {w c : ℝ} (hw : 0<w) (cw : c<w) :
    ∃ M ∈ Ioo (0:ℝ) 1, ∀ {n : ℕ}, 0<n → ∀ p ∈ angularDomain w,
      angularSlope n (sqrt p.1) p.2 w≤c → p.1≤M := by
  have large := SE2Inverse.ComplementDrift.complete_quarter_limit.eventually_gt_atTop (c/(w-c))
  obtain ⟨a,ha,H⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp large
  let M := max a (1/2:ℝ)
  refine ⟨M,⟨lt_max_of_lt_right (by norm_num),max_lt ha (by norm_num)⟩,?_⟩
  intro n hn p hp hc
  by_contra! h
  have pm : p.1<1 := hp.2.1
  have above := H (show p.1∈Ioo a 1 from ⟨(le_max_left a _).trans_lt h,pm⟩)
  obtain ⟨low,high⟩ := angular_sublevel_drift hn hw cw hp hc
  obtain ⟨hk,_,_⟩ := angular_domain_bounds hw hp
  have gap : 0<arcDrift (sqrt p.1) (π/2) := sub_pos.mpr (by simpa only [full_K,full_E,K] using (full _ hk.1 hk.2).E_lt_K)
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have cmp := le_mul_of_one_le_left gap.le (show 1≤2*(n:ℝ) by linarith)
  change c/(w-c)<arcDrift (sqrt p.1) (π/2) at above
  exact above.not_ge (cmp.trans (low.trans high.le))
end JacobiConcrete.HalfTurn
