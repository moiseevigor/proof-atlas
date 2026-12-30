import Mathlib.Topology.MetricSpace.ProperSpace.Real
noncomputable section
namespace SE2Inverse
open Set Filter
open scoped Topology

/-- On a compact source set, convergence of targets to a singleton fiber
forces convergence of any selection of their sources. -/
theorem fold_compact_fiber_limit {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {s : Set X} (compact : IsCompact s) {F : X → Y} (cont : ContinuousOn F s)
    {p : X} {v : Y} (unique : ∀ q ∈ s, F q=v → q=p)
    {f : Filter ι} {u : ι → X} (inside : ∀ᶠ i in f, u i∈s)
    (target : Tendsto (F ∘ u) f (𝓝 v)) : Tendsto u f (𝓝 p) := by
  apply tendsto_nhds.mpr
  intro o op po
  have closed := ((compact.inter_right op.isClosed_compl).image_of_continuousOn
    (cont.mono inter_subset_left)).isClosed
  have miss : v ∉ F '' (s ∩ oᶜ) := by
    rintro ⟨q,⟨qs,qo⟩,eq⟩
    exact qo (unique q qs eq ▸ po)
  have avoid := target (closed.isOpen_compl.mem_nhds miss)
  filter_upwards [inside,avoid] with i hi away
  by_contra outside
  exact away ⟨u i,⟨hi,outside⟩,rfl⟩
end SE2Inverse
