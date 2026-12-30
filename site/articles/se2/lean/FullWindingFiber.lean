import SE2Conjugate.RawWindingFiber

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- All initial momenta and positive times reaching the target modulo a full turn. -/
abbrev FullWindingFiber (x y θ : ℝ) :=
  {v : Fin 4 → ℝ // ∃ l : ℤ, physicalWindingSource x y θ l v}

/-- The full physical fiber splits as the zero-lift sources and one copy
of the nonzero integers. Equality here counts initial data and flight time. -/
def fullWindingEquiv {x y θ : ℝ} (space : x ≠ 0 ∨ y ≠ 0)
    (angle : θ ∈ Ioo (-π) π) (head : θ ≠ 0) :
    ({v // physicalWindingSource x y θ 0 v} ⊕ {l : ℤ // l ≠ 0}) ≃
      FullWindingFiber x y θ := by
  let e := physicalWindingEquiv space angle head
  let zero (v : {v // physicalWindingSource x y θ 0 v}) : FullWindingFiber x y θ :=
    ⟨v.val, 0, v.property⟩
  let nonzero (i : {l : ℤ // l ≠ 0}) : FullWindingFiber x y θ :=
    ⟨(e i).val, (e i).property.imp (fun _ h => h.2)⟩
  have disjoint (v i) : zero v ≠ nonzero i := by
    intro eq
    have same : v.val = (e i).val := congrArg (fun z : FullWindingFiber x y θ => z.val) eq
    obtain ⟨j, hj, hit⟩ := (e i).property
    exact hj (physical_winding_label_unique hit (same ▸ v.property))
  apply Equiv.ofBijective (Sum.elim zero nonzero)
  constructor
  · intro a b eq
    cases a with
    | inl v =>
      cases b with
      | inl w => exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : FullWindingFiber x y θ => z.val) eq))
      | inr i => exact (disjoint v i eq).elim
    | inr i =>
      cases b with
      | inl v => exact (disjoint v i eq.symm).elim
      | inr j => exact congrArg Sum.inr (e.injective (Subtype.ext (congrArg (fun z : FullWindingFiber x y θ => z.val) eq)))
  · rintro ⟨v, l, hit⟩
    by_cases h : l = 0
    · subst l; exact ⟨Sum.inl ⟨v,hit⟩, rfl⟩
    · let z := (⟨v,l,h,hit⟩ : {v // ∃ l : ℤ, l ≠ 0 ∧ physicalWindingSource x y θ l v})
      exact ⟨Sum.inr (e.symm z), Subtype.ext (congrArg (fun s : {v // ∃ l : ℤ, l ≠ 0 ∧ physicalWindingSource x y θ l v} => s.val) (e.apply_symm_apply z))⟩

/-- Cardinal addition counts two disjoint families of physical sources. -/
theorem full_winding_cardinal {x y θ : ℝ} (space : x ≠ 0 ∨ y ≠ 0)
    (angle : θ ∈ Ioo (-π) π) (head : θ ≠ 0) :
    Cardinal.mk (FullWindingFiber x y θ) =
      Cardinal.mk {v // physicalWindingSource x y θ 0 v} + Cardinal.mk {l : ℤ // l ≠ 0} := by
  simpa only [Cardinal.mk_sum, Cardinal.lift_id] using
    Cardinal.mk_congr (fullWindingEquiv space angle head).symm

/-- Infinitude requires no bound on the zero-winding part. -/
theorem full_winding_infinite {x y θ : ℝ} (space : x ≠ 0 ∨ y ≠ 0)
    (angle : θ ∈ Ioo (-π) π) (head : θ ≠ 0) : Infinite (FullWindingFiber x y θ) := by
  obtain ⟨_, inst⟩ := nonzero_winding_countably_infinite space angle head
  let includeSource (v : {v // ∃ l : ℤ, l ≠ 0 ∧ physicalWindingSource x y θ l v}) :
      FullWindingFiber x y θ := ⟨v.val, v.property.imp (fun _ h => h.2)⟩
  exact Infinite.of_injective includeSource (fun _ _ h => Subtype.ext (congrArg (fun z : FullWindingFiber x y θ => z.val) h))

/-- The outstanding upper bound on the full fiber is exactly countability
at winding zero. In particular any finite zero-winding fiber suffices. -/
theorem full_winding_countable_iff {x y θ : ℝ} (space : x ≠ 0 ∨ y ≠ 0)
    (angle : θ ∈ Ioo (-π) π) (head : θ ≠ 0) :
    Countable (FullWindingFiber x y θ) ↔ Countable {v // physicalWindingSource x y θ 0 v} := by
  let e := fullWindingEquiv space angle head
  constructor
  · intro inst
    exact (e.injective.comp Sum.inl_injective).countable
  · intro inst
    exact e.symm.injective.countable

/-- The nonzero-winding family of the nine-source example, directly in
the Cartesian target coordinates used by the paper. -/
theorem nine_source_nonzero_windings :
    let S := {v : Fin 4 → ℝ // ∃ l : ℤ, l ≠ 0 ∧
      physicalWindingSource (48/25) (-264/25) (2*arctan (3/4)) l v}
    Countable S ∧ Infinite S := by
  have pos : 0 < arctan (3/4 : ℝ) := arctan_pos.mpr (by norm_num)
  have bound := arctan_lt_pi_div_two (3/4 : ℝ)
  exact nonzero_winding_countably_infinite (Or.inl (by norm_num))
    ⟨by linarith [Real.pi_pos], by linarith⟩ (by positivity)

end JacobiConcrete.Winding
