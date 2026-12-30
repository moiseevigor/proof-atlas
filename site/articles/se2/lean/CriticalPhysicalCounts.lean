import SE2Conjugate.CriticalAdmissibleWindow
import SE2Conjugate.CriticalSourceConfinement
import SE2Conjugate.CriticalSourceTransfer

noncomputable section
namespace JacobiConcrete.HalfTurn
open Filter Set Real SE2Inverse.ZeroHeading.Scalar
open scoped Topology

/-- Complete selected-family counts at sufficiently large scale in every
nondegenerate critical regime. A positive label gives two sources with
strictly ordered offsets, and a negative label gives the empty set. -/
theorem critical_physical_counts {U V w ν : ℝ} (hu : 0<U) (hv : 0<V) (hw : 0<w)
    (hn : 1≤ν) (sector : w*V<U) (hm : targetThreshold U V w∈Ioo (0:ℝ) 1)
    (root : 2*ν*completeGap (targetThreshold U V w)=sqrt (U^2+V^2)/sqrt (1+w^2)) :
    let t := sqrt (w*V/U)
    let H := dilationResidual U V w ν 1
    let L := deriv (fun τ => H (τ,t)) 0
    let A := 8*ν*deriv completeGap (targetThreshold U V w)*(U/sqrt (U^2+V^2))^2/(1+w^2)
    let b := deriv (fun τ => fiberDerivative H (τ,t)) 0
    let κ := deriv (deriv (fun τ => H (τ,t))) 0 / 2 + b^2/(4*A)
    (L≠0 → ∀ᶠ s in atTop, sourceCountBySign (dilationSources U V w ν 1 s) w L ∧
      sourceCountBySign (dilationSources U V w ν (-1) s) w (-L)) ∧
    (L=0 → κ≠0 → ∀ᶠ s in atTop, sourceCountBySign (dilationSources U V w ν 1 s) w κ ∧
      sourceCountBySign (dilationSources U V w ν (-1) s) w κ) := by
  intro t H L A b κ
  have P := critical_admissible_neighborhood hu hv hw sector hm 1
  have N := critical_admissible_neighborhood hu hv hw sector hm (-1)
  obtain ⟨T,hT,O,hO,rect⟩ := mem_nhds_prod_iff.mp (P.and N)
  obtain ⟨l,r,lt',tr,sub,linear,quad⟩ :=
    critical_signed_window_counts hu hv hw (zero_lt_one.trans_le hn) sector hm root O hO
  obtain ⟨S,_,conf⟩ := critical_source_confinement hu hv hw hn hm root isOpen_Ioo ⟨lt',tr⟩
  have inv : Tendsto (fun s : ℝ => 1/s) atTop (𝓝[>] 0) := by
    simpa [one_div] using (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))
  have joint {lp ln : ℝ}
      (counts : ∀ᶠ τ in 𝓝[>] (0:ℝ), windowCountBySign (fun x => H (τ,x)) l r lp ∧
        windowCountBySign (fun x => dilationResidual U V w ν (-1) (τ,x)) l r ln) :
      ∀ᶠ s in atTop, sourceCountBySign (dilationSources U V w ν 1 s) w lp ∧
        sourceCountBySign (dilationSources U V w ν (-1) s) w ln := by
    filter_upwards [inv.eventually counts,(inv.mono_right nhdsWithin_le_nhds) hT,
      eventually_ge_atTop S,eventually_gt_atTop (0:ℝ)] with s h good large hs
    have cover (ε : ℝ) (sign : ε^2=1) (p : ℝ×ℝ) (hp : p∈dilationSources U V w ν ε s) :
        offset w p.1 p.2∈Icc l r := by
      obtain ⟨hk,ha,inside,u,v⟩ := hp
      exact Ioo_subset_Icc_self (conf s large ε p.1 p.2 sign hk ha inside u v)
    have domain (x : ℝ) (hx : x∈Icc l r) := rect (show ((1/s,x):ℝ×ℝ)∈T ×ˢ O from ⟨good,sub hx⟩)
    exact ⟨critical_window_transfer hu hw hs (fun x hx => (domain x hx).1) (cover 1 (by norm_num)) h.1,
      critical_window_transfer hu hw hs (fun x hx => (domain x hx).2) (cover (-1) (by norm_num)) h.2⟩
  exact ⟨fun h => joint (linear h),fun h k => joint (quad h k)⟩

end JacobiConcrete.HalfTurn
