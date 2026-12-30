import SE2Conjugate.SeamCellCount

open Set Real

namespace JacobiConcrete.Seam

/-- On every interior modulus interval around the actual short-branch minimum,
nearby radii have zero, one or two preimages on that branch. -/
theorem short_minimum_local_count {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ c ∈ Ioo (s^2) 1, shortRadius n s c = threshold n s ∧
      ∀ l r : ℝ, s^2 < l → l < c → c < r → r < 1 →
      ∀ R : ℝ, R < min (shortRadius n s l) (shortRadius n s r) →
        {m ∈ Ioo l r | shortRadius n s m = R}.encard =
        if R < threshold n s then 0 else if R = threshold n s then 1 else 2 := by
  obtain ⟨c,hc,hz,down,up⟩ := minimum_branches hs hs1 hn
  obtain ⟨c',hc',hmin,thr⟩ := threshold_attained hs hs1 hn
  have hz' := (hmin.isLocalMin (Ioo_mem_nhds hc'.1 hc'.2)).deriv_eq_zero
  have same := (radius_slope_increasing hs hs1 n).injOn hc' hc (hz'.trans hz.symm)
  subst c'
  refine ⟨c,hc,thr.symm,?_⟩
  intro l r hl hlc hcr hr R cap
  rw [thr]
  let S := shortRadius n s
  change {m ∈ Ioo l r | S m = R}.encard = if R < S c then 0 else if R = S c then 1 else 2
  have cont : ContinuousOn S (Ioo (s^2) 1) := by
    intro m hm
    exact ((continuousAt_const.mul (drift_derivative ⟨(sq_nonneg s).trans_lt hm.1, hm.2⟩).continuousAt).add
      (continuousAt_const.mul (short_modulus_derivative hs hs1 hm.1).continuousAt)).continuousWithinAt
  have left := down.mono (show Icc l c ⊆ Ioc (s^2) c from fun _ h => ⟨hl.trans_le h.1,h.2⟩)
  have right := up.mono (show Icc c r ⊆ Ico c 1 from fun _ h => ⟨h.1,h.2.trans_lt hr⟩)
  split_ifs with low hit
  · have empty : {m ∈ Ioo l r | S m = R} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro m hm
      exact low.not_ge (hm.2 ▸ hmin (show m∈Ioo (s^2) 1 from ⟨hl.trans hm.1.1,hm.1.2.trans hr⟩))
    rw [empty, encard_empty]
  · have single : {m ∈ Ioo l r | S m = R} = {c} := by
      ext m
      constructor
      · intro hm
        rcases lt_trichotomy m c with h|h|h
        · exact False.elim ((left ⟨hm.1.1.le,h.le⟩ ⟨hlc.le,le_rfl⟩ h).ne (hit.symm.trans hm.2.symm))
        · exact h
        · exact False.elim ((right ⟨le_rfl,hcr.le⟩ ⟨h.le,hm.1.2.le⟩ h).ne (hit.symm.trans hm.2.symm))
      · rintro rfl
        exact ⟨⟨hlc,hcr⟩,hit.symm⟩
    rw [single,encard_singleton]
  · have above : S c < R := lt_of_le_of_ne (le_of_not_gt low) (Ne.symm hit)
    have lc := cont.mono (show Icc l c ⊆ Ioo (s^2) 1 from fun _ h => ⟨hl.trans_le h.1,h.2.trans_lt hc.2⟩)
    have rc := cont.mono (show Icc c r ⊆ Ioo (s^2) 1 from fun _ h => ⟨hc.1.trans_le h.1,h.2.trans_lt hr⟩)
    obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo' hlc.le lc (show R∈Ioo (S c) (S l) from ⟨above,lt_of_lt_of_le cap (min_le_left _ _)⟩)
    obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo hcr.le rc (show R∈Ioo (S c) (S r) from ⟨above,lt_of_lt_of_le cap (min_le_right _ _)⟩)
    have pair : {m ∈ Ioo l r | S m = R} = {x,y} := by
      ext m
      constructor
      · intro hm
        rcases le_or_gt m c with h|h
        · exact Or.inl (left.injOn ⟨hm.1.1.le,h⟩ ⟨hx.1.le,hx.2.le⟩ (hm.2.trans ex.symm))
        · exact Or.inr (right.injOn ⟨h.le,hm.1.2.le⟩ ⟨hy.1.le,hy.2.le⟩ (hm.2.trans ey.symm))
      · rintro (rfl|rfl)
        · exact ⟨⟨hx.1,hx.2.trans hcr⟩,ex⟩
        · exact ⟨⟨hlc.trans hy.1,hy.2⟩,ey⟩
    rw [pair,encard_pair (hx.2.trans hy.1).ne]

end JacobiConcrete.Seam
