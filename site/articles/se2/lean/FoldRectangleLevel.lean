import SE2Conjugate.FoldCompactFiber
import Mathlib.Topology.Order.IntermediateValue
noncomputable section
namespace SE2Inverse
open Set Filter
open scoped Topology
/-- The nonempty horizontal fibers of a fixed-V level are singletons.
Their allowed heights form an interval determined by the two vertical edges. -/
theorem fold_rectangle_level {V : ℝ×ℝ → ℝ} {a b c d v : ℝ} (ab : a≤b)
    (cont : ContinuousOn V (Icc a b ×ˢ Icc c d))
    (inc : ∀ y∈Icc c d, StrictMonoOn (fun x => V (x,y)) (Icc a b))
    (left : MonotoneOn (fun y => V (a,y)) (Icc c d))
    (right : MonotoneOn (fun y => V (b,y)) (Icc c d)) :
    let S := {y∈Icc c d | V (a,y)≤v ∧ v≤V (b,y)}
    OrdConnected S ∧ ∀ y∈Icc c d, (y∈S ↔ ∃! x, x∈Icc a b ∧ V (x,y)=v) := by
  intro S
  constructor
  · constructor
    intro lo hlo hi hhi y h
    have yl : y∈Icc c d := ⟨hlo.1.1.trans h.1,h.2.trans hhi.1.2⟩
    exact ⟨yl,(left yl hhi.1 h.2).trans hhi.2.1,hlo.2.2.trans (right hlo.1 yl h.1)⟩
  · intro y hy
    have co : ContinuousOn (fun x => V (x,y)) (Icc a b) := cont.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hy⟩)
    constructor
    · intro h
      obtain ⟨x,hx,eq⟩ := intermediate_value_Icc ab co h.2
      exact ⟨x,⟨hx,eq⟩,fun z hz => (inc y hy).injOn hz.1 hx (hz.2.trans eq.symm)⟩
    · rintro ⟨x,⟨hx,eq⟩,_⟩
      exact ⟨hy,((inc y hy).monotoneOn (left_mem_Icc.mpr ab) hx hx.1).trans_eq eq,
        eq.symm.trans_le ((inc y hy).monotoneOn hx (right_mem_Icc.mpr ab) hx.2)⟩

/-- The unique section of a compact rectangle level varies continuously
up to its endpoints, even when it meets a rectangle corner. -/
theorem fold_rectangle_section {V : ℝ×ℝ → ℝ} {a b c d v : ℝ} (ab : a≤b)
    (co : ContinuousOn V (Icc a b ×ˢ Icc c d))
    (inc : ∀ y∈Icc c d, StrictMonoOn (fun x => V (x,y)) (Icc a b))
    (left : MonotoneOn (fun y => V (a,y)) (Icc c d))
    (right : MonotoneOn (fun y => V (b,y)) (Icc c d)) :
    let S := {y∈Icc c d | V (a,y)≤v ∧ v≤V (b,y)}
    ∃ x : ℝ → ℝ, ContinuousOn x S ∧ ∀ y∈S, x y∈Icc a b ∧ V (x y,y)=v := by
  classical
  intro S
  have fibers := (fold_rectangle_level (v:=v) ab co inc left right).2
  have ex (y) (h : y∈S) := ((fibers y h.1).1 h).exists
  let x := fun y => if h : y∈S then (ex y h).choose else a
  have hit (y) (h : y∈S) : x y∈Icc a b ∧ V (x y,y)=v := by
    simpa only [x,dif_pos h] using (ex y h).choose_spec
  refine ⟨x,?_,hit⟩
  intro y hy
  let graph := fun t => (x t,t)
  let F := fun p : ℝ×ℝ => (p.2,V p)
  have near : ∀ᶠ t in 𝓝[S] y, t∈S := self_mem_nhdsWithin
  have inside : ∀ᶠ t in 𝓝[S] y, graph t∈Icc a b ×ˢ Icc c d :=
    near.mono fun t ht => ⟨(hit t ht).1,ht.1⟩
  have constant : Tendsto (fun t => V (graph t)) (𝓝[S] y) (𝓝 v) :=
    tendsto_const_nhds.congr' (near.mono fun t ht => (hit t ht).2.symm)
  have target : Tendsto (F ∘ graph) (𝓝[S] y) (𝓝 (y,v)) :=
    (continuousWithinAt_id (s:=S) (x:=y)).tendsto.prodMk_nhds constant
  have unique (q) (hq : q∈Icc a b ×ˢ Icc c d) (eq : F q=(y,v)) : q=graph y := by
    obtain ⟨qx,qy⟩ := q
    obtain ⟨rfl,val⟩ := Prod.mk.inj eq
    exact Prod.ext ((inc _ hy.1).injOn hq.1 (hit _ hy).1 (val.trans (hit _ hy).2.symm)) rfl
  have g := fold_compact_fiber_limit (isCompact_Icc.prod isCompact_Icc)
    (continuous_snd.continuousOn.prodMk co) unique inside target
  exact continuousAt_fst.tendsto.comp g
end SE2Inverse
