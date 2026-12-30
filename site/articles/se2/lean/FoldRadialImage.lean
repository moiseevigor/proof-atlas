import SE2Conjugate.FoldExtremeFiber
import Mathlib.Analysis.Convex.Topology

noncomputable section
namespace SE2Inverse
open Set Filter
open scoped Topology

/-- A compact convex slope sublevel has a single radial window. Nonvanishing
of the horizontal derivative on its interior removes precisely the two endpoint
levels from the image of the interior. -/
theorem fold_radial_window_image {S : Set (ℝ × ℝ)} {V : ℝ × ℝ → ℝ}
    (compact : IsCompact S) (convex : Convex ℝ S) (inside : (interior S).Nonempty)
    (co : ContinuousOn V S) (reg : ∀ q ∈ interior S, fderiv ℝ V q (1,0) ≠ 0) :
    ∃ lo hi, lo < hi ∧ V '' S = Icc lo hi ∧ V '' interior S = Ioo lo hi := by
  obtain ⟨l, hl, low⟩ := compact.exists_isMinOn (inside.mono interior_subset) co
  obtain ⟨r, hr, high⟩ := compact.exists_isMaxOn (inside.mono interior_subset) co
  have limits : S ⊆ closure (interior S) := by
    rw [convex.closure_interior_eq_closure_of_nonempty_interior inside]
    exact subset_closure
  have := mem_closure_iff_nhdsWithin_neBot.mp (limits hl)
  have := mem_closure_iff_nhdsWithin_neBot.mp (limits hr)
  have inner : V '' interior S = Ioo (V l) (V r) := by
    apply Subset.antisymm
    · rintro _ ⟨q,hq,rfl⟩
      have n := mem_interior_iff_mem_nhds.mp hq
      constructor
      · apply lt_of_le_of_ne (low (interior_subset hq))
        intro eq
        have extremum : IsMinOn V S q := fun p hp => eq ▸ low hp
        exact reg q hq (by rw [(extremum.isLocalMin n).fderiv_eq_zero]; rfl)
      · apply lt_of_le_of_ne (high (interior_subset hq))
        intro eq
        have extremum : IsMaxOn V S q := fun p hp => eq.symm ▸ high hp
        exact reg q hq (by rw [(extremum.isLocalMax n).fderiv_eq_zero]; rfl)
    · exact convex.interior.isPreconnected.intermediate_value_Ioo
        (l₁ := 𝓝[interior S] l) (l₂ := 𝓝[interior S] r) inf_le_right inf_le_right
        (co.mono interior_subset) ((co l hl).mono interior_subset) ((co r hr).mono interior_subset)
  obtain ⟨q,hq⟩ := inside
  have middle := inner ▸ (mem_image_of_mem V hq)
  refine ⟨V l, V r, middle.1.trans middle.2, ?_, inner⟩
  exact Subset.antisymm (by rintro _ ⟨p,hp,rfl⟩; exact ⟨low hp, high hp⟩)
    (convex.isPreconnected.intermediate_value hl hr co)
end SE2Inverse
