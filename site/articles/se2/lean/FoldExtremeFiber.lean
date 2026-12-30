import SE2Conjugate.FoldLevelCount

noncomputable section
namespace SE2Inverse
open Set Filter
open scoped Topology

/-- At either extreme of V on a localized sublevel, the slope constraint is active.
An interior extremum with slack would annihilate the horizontal derivative. -/
theorem fold_extreme_boundary {S : Set (ℝ × ℝ)} {B V : ℝ × ℝ → ℝ} {h : ℝ} {q : ℝ × ℝ}
    (inside : S ∈ 𝓝 q) (co : ContinuousAt B q) (sub : B q ≤ h)
    (extreme : IsMinOn V {p ∈ S | B p ≤ h} q ∨ IsMaxOn V {p ∈ S | B p ≤ h} q)
    (horizontal : fderiv ℝ V q (1,0) ≠ 0) : B q = h := by
  by_contra neq
  have slack := lt_of_le_of_ne sub neq
  have neighborhood : {p ∈ S | B p ≤ h} ∈ 𝓝 q := by
    filter_upwards [inside, co (Iio_mem_nhds slack)] with p hp below
    exact ⟨hp, le_of_lt below⟩
  have zero : fderiv ℝ V q = 0 := by
    rcases extreme with low | high
    · exact (low.isLocalMin neighborhood).fderiv_eq_zero
    · exact (high.isLocalMax neighborhood).fderiv_eq_zero
  exact horizontal (by simp [zero])

/-- An attained extreme radial level has exactly one quadratic contact on
its fixed-V graph, assuming localization and the stationary curvature test. -/
theorem fold_extreme_level_singleton {S : Set (ℝ × ℝ)} {B V : ℝ × ℝ → ℝ}
    {x : ℝ → ℝ} {a b h v : ℝ}
    (level : ∀ t ∈ Icc a b, V (x t,t) = v)
    (localize : ∀ t ∈ Icc a b, B (x t,t) ≤ h →
      S ∈ 𝓝 (x t,t) ∧ ContinuousAt B (x t,t) ∧ fderiv ℝ V (x t,t) (1,0) ≠ 0)
    (extreme : (∀ p ∈ S, B p ≤ h → v ≤ V p) ∨ (∀ p ∈ S, B p ≤ h → V p ≤ v))
    (attained : ∃ t ∈ Icc a b, B (x t,t) ≤ h)
    (co : ContinuousOn (fun t => B (x t,t)) (Icc a b))
    (curv : ∀ t ∈ Ioo a b, deriv (fun s => B (x s,s)) t = 0 →
      0 < deriv (deriv (fun s => B (x s,s))) t)
    (left : h < B (x a,a)) (right : h < B (x b,b)) :
    ∃ m ∈ Ioo a b, {t ∈ Icc a b | B (x t,t) = h} = {m} ∧
      deriv (fun s => B (x s,s)) m = 0 ∧ 0 < deriv (deriv (fun s => B (x s,s))) m := by
  obtain ⟨t, ht, sub⟩ := attained
  obtain ⟨m, hm, least, _, tangent, _⟩ :=
    fold_level_root_count (ht.1.trans ht.2) co curv left right
  have below : B (x m,m) ≤ h := (least ht).trans sub
  obtain ⟨inside, cont, nonzero⟩ := localize m hm below
  have bound : IsMinOn V {p ∈ S | B p ≤ h} (x m,m) ∨ IsMaxOn V {p ∈ S | B p ≤ h} (x m,m) := by
    rcases extreme with low | high
    · exact Or.inl (fun p hp => (level m hm).trans_le (low p hp.1 hp.2))
    · exact Or.inr (fun p hp => (high p hp.1 hp.2).trans_eq (level m hm).symm)
  have contact := fold_extreme_boundary inside cont below bound nonzero
  refine ⟨m, ⟨lt_of_le_of_ne hm.1 ?_, lt_of_le_of_ne hm.2 ?_⟩, tangent contact.symm⟩
  · rintro rfl
    exact left.ne contact.symm
  · rintro rfl
    exact right.ne contact.symm
end SE2Inverse
