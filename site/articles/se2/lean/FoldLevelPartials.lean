import SE2Conjugate.FoldRectangleLevel
import SE2Conjugate.FoldClockPlane
noncomputable section
namespace SE2Inverse
open Set
/-- The two certified positive partials produce the continuous level graph
without assuming a parametrization, monotonicity, or any inverse branches. -/
theorem fold_level_graph_of_partials {V : ℝ×ℝ → ℝ} {a b c d v : ℝ} (ab : a≤b)
    (diff : ∀ p∈Icc a b ×ˢ Icc c d, DifferentiableAt ℝ V p)
    (pos : ∀ p∈Icc a b ×ˢ Icc c d, 0<fderiv ℝ V p (1,0) ∧ 0<fderiv ℝ V p (0,1)) :
    let S := {y∈Icc c d | V (a,y)≤v ∧ v≤V (b,y)}
    OrdConnected S ∧ ∃ x : ℝ → ℝ, ContinuousOn x S ∧
      ∀ y∈Icc c d, ∀ t∈Icc a b, V (t,y)=v ↔ y∈S ∧ t=x y := by
  intro S
  have co : ContinuousOn V (Icc a b ×ˢ Icc c d) := fun p hp => (diff p hp).continuousAt.continuousWithinAt
  have inc (y) (hy : y∈Icc c d) : StrictMonoOn (fun t => V (t,y)) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (co.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hy⟩))
    intro t ht
    rw [interior_Icc] at ht
    have mem : (t,y)∈Icc a b ×ˢ Icc c d := ⟨⟨ht.1.le,ht.2.le⟩,hy⟩
    have rate := (diff _ mem).hasFDerivAt.comp_hasDerivAt (f':=(1,0)) (f:=fun s : ℝ => (s,y)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
    exact rate.deriv.symm ▸ (pos _ mem).1
  have edge (t) (ht : t∈Icc a b) : MonotoneOn (fun y => V (t,y)) (Icc c d) := by
    apply StrictMonoOn.monotoneOn
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (co.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨ht,hy⟩))
    intro y hy
    rw [interior_Icc] at hy
    have mem : (t,y)∈Icc a b ×ˢ Icc c d := ⟨ht,⟨hy.1.le,hy.2.le⟩⟩
    have rate := (diff _ mem).hasFDerivAt.comp_hasDerivAt (f':=(0,1)) (f:=fun s : ℝ => (t,s)) y
      ((hasDerivAt_const y t).prodMk (hasDerivAt_id' y))
    exact rate.deriv.symm ▸ (pos _ mem).2
  have left := edge a (left_mem_Icc.mpr ab)
  have right := edge b (right_mem_Icc.mpr ab)
  obtain ⟨connected,fibers⟩ := fold_rectangle_level (v:=v) ab co inc left right
  obtain ⟨x,ct,hit⟩ := fold_rectangle_section (v:=v) ab co inc left right
  refine ⟨connected,x,ct,?_⟩
  intro y hy t ht
  constructor
  · intro eq
    have existsUnique : ∃! z, z∈Icc a b ∧ V (z,y)=v :=
      ⟨t,⟨ht,eq⟩,fun z hz => (inc y hy).injOn hz.1 ht (hz.2.trans eq.symm)⟩
    have sy := (fibers y hy).2 existsUnique
    exact ⟨sy,(inc y hy).injOn ht (hit y sy).1 (eq.trans (hit y sy).2.symm)⟩
  · rintro ⟨sy,rfl⟩
    exact (hit y sy).2
end SE2Inverse
