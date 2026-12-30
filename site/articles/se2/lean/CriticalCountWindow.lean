import Mathlib.Analysis.Calculus.ContDiff.Deriv
import SE2Conjugate.CriticalDilationSplit
import SE2Conjugate.MovingScalarMinimum

noncomputable section
namespace JacobiConcrete.HalfTurn
open Filter Set SE2Inverse.ZeroHeading.Scalar
open scoped Topology ContDiff

/-- Two simple roots exhaust the specified interval. -/
def twoWindowRoots (f : ℝ → ℝ) (a b : ℝ) :=
  ∃ l ∈ Ioo a b, ∃ r ∈ Ioo a b, l<r ∧ 0<deriv f l ∧ deriv f r<0 ∧
    ∀ x ∈ Icc a b, f x=0 ↔ x=l ∨ x=r

/-- Choose one closed offset interval valid for every nearby inverse scale.
The surrounding neighborhood can be prescribed by source reconstruction. -/
theorem critical_count_window {H : ℝ×ℝ → ℝ} {c : ℝ → ℝ} {t : ℝ} {O : Set ℝ}
    (allowed : O ∈ 𝓝 t) (sm : ContDiffAt ℝ 2 H (0,t)) (base : c 0=t)
    (cc : ContinuousAt c 0) (stat : ∀ᶠ τ in 𝓝 0, fiberDerivative H (τ,c τ)=0)
    (curv : ∀ᶠ z in 𝓝 ((0,t) : ℝ×ℝ), fiberDerivative (fiberDerivative H) z<0)
    (strict : ∀ᶠ x in 𝓝[≠] t, H (0,x)<0) :
    ∃ a b : ℝ, a<t ∧ t<b ∧ Icc a b ⊆ O ∧ ∀ᶠ τ in 𝓝 0,
      (0<H (τ,c τ) → twoWindowRoots (fun x => H (τ,x)) a b) ∧
      (H (τ,c τ)<0 → ∀ x∈Icc a b, H (τ,x)<0) := by
  obtain ⟨T,hT,X,hX,rect⟩ := mem_nhds_prod_iff.mp ((sm.eventually (by decide)).and curv)
  have excl : ∀ᶠ x in 𝓝 t, x≠t → H (0,x)<0 := eventually_nhdsWithin_iff.mp strict
  obtain ⟨u,v,⟨ut,tv⟩,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (inter_mem hX allowed) excl)
  obtain ⟨a,ua,at'⟩ := exists_between ut
  obtain ⟨b,tb,bv⟩ := exists_between tv
  have within (x : ℝ) (hx : x∈Icc a b) := inside (show x∈Ioo u v from ⟨ua.trans_le hx.1,hx.2.trans_lt bv⟩)
  have ab := at'.trans tb
  have ha := within a ⟨le_rfl,ab.le⟩
  have hb := within b ⟨ab.le,le_rfl⟩
  have endpoint (x : ℝ) (h : x∈X) (neg : H (0,x)<0) : ∀ᶠ τ in 𝓝 0, H (τ,x)<0 := by
    have q := rect (show ((0,x):ℝ×ℝ)∈T ×ˢ X from ⟨mem_of_mem_nhds hT,h⟩)
    have C : ContinuousAt H (0,x) := (show ContDiffAt ℝ 2 H (0,x) from q.1).continuousAt
    have line : ContinuousAt (fun τ : ℝ => (τ,x)) 0 := continuousAt_id.prodMk continuousAt_const
    exact (C.comp (f:=fun τ : ℝ => (τ,x)) line).eventually (gt_mem_nhds neg)
  have peak : ∀ᶠ τ in 𝓝 0, c τ ∈ Ioo a b := cc (by rw [base]; exact Ioo_mem_nhds at' tb)
  refine ⟨a,b,at',tb,fun x hx => (within x hx).1.2,?_⟩
  filter_upwards [hT,stat,peak,endpoint a ha.1.1 (ha.2 at'.ne),endpoint b hb.1.1 (hb.2 tb.ne')]
    with τ hτ st hc left right
  have good (x : ℝ) (hx : x∈Icc a b) := rect (show (τ,x)∈T ×ˢ X from ⟨hτ,(within x hx).1.1⟩)
  have smooth (x : ℝ) (hx : x∈Icc a b) : ContDiffAt ℝ 2 (fun y => H (τ,y)) x :=
    (show ContDiffAt ℝ 2 H (τ,x) from (good x hx).1).comp x (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨two,none⟩ := SE2Inverse.CriticalSplit.concave_peak_counts hc.1 hc.2
    (fun x hx => (smooth x hx).continuousAt.continuousWithinAt)
    (fun x hx => ((smooth x hx).derivWithin (m:=1) (by norm_num)).continuousAt.continuousWithinAt)
    (fun x hx => (good x (Ioo_subset_Icc_self hx)).2) st left right
  refine ⟨?_,none⟩
  intro pos
  obtain ⟨l,hl,r,hr,dl,dr,all⟩ := two pos
  exact ⟨l,⟨hl.1,hl.2.trans hc.2⟩,r,⟨hc.1.trans hr.1,hr.2⟩,hl.2.trans hr.1,dl,dr,all⟩

end JacobiConcrete.HalfTurn
