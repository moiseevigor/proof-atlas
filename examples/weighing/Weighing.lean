theorem possibleChange {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
    (a b l u m v s t q : α) :
    let z := b - a - q
    (∃ x y e f : α,
      x + e = a ∧ y + f = b ∧ y - x = q ∧
      (l ≤ e ∧ e ≤ u) ∧ (m ≤ f ∧ f ≤ v) ∧
      (s ≤ f - e ∧ f - e ≤ t)) ↔
    l ≤ u ∧ m ≤ v ∧ s ≤ z ∧ z ≤ t ∧ m - u ≤ z ∧ z ≤ v - l := by
  dsimp only
  constructor
  · rintro ⟨x, y, e, f, ha, hb, hq, he, hf, hd⟩
    grind
  · rintro ⟨hl, hm, hs, ht, hlow, hhigh⟩
    let d := b - a - q
    by_cases h : m - d ≤ l
    · exact ⟨a - l, b - (l + d), l, l + d, by unfold d at *; grind⟩
    · exact ⟨a - (m - d), b - m, m - d, m, by unfold d at *; grind⟩

-- Apply the exact archived theorem to the simulated calibration and its boundary.
theorem calibrationInterval (q : Rat) :
    (∃ x y e f : Rat,
      x + e = 10 ∧ y + f = 53/5 ∧ y - x = q ∧
      (-1/5 ≤ e ∧ e ≤ 3/10) ∧ (-1/10 ≤ f ∧ f ≤ 2/5) ∧
      (-1/5 ≤ f - e ∧ f - e ≤ 3/20)) ↔
    9/20 ≤ q ∧ q ≤ 4/5 := by
  refine Iff.trans (possibleChange 10 (53/5) (-1/5) (3/10) (-1/10) (2/5) (-1/5) (3/20) q) ?_
  grind

-- Symmetric radii and stability. The two restrictions on z hold simultaneously.
theorem symmetricChange (a b r d q : Rat) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    (∃ x y e f : Rat,
      x + e = a ∧ y + f = b ∧ y - x = q ∧
      (-r ≤ e ∧ e ≤ r) ∧ (-r ≤ f ∧ f ≤ r) ∧
      (-d ≤ f - e ∧ f - e ≤ d)) ↔
    b - a - min (2*r) d ≤ q ∧ q ≤ b - a + min (2*r) d := by
  refine Iff.trans (possibleChange a b (-r) r (-r) r (-d) d q) ?_
  by_cases h : 2*r ≤ d
  · have eq : min (2*r) d = 2*r := by grind
    rw [eq]
    grind
  · have eq : min (2*r) d = d := by grind
    rw [eq]
    grind

-- A loss is the negative of the change. Use the same signed errors in both directions.
theorem symmetricLoss (a b r d q : Rat) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    (∃ x y e f : Rat,
      x + e = a ∧ y + f = b ∧ x - y = q ∧
      (-r ≤ e ∧ e ≤ r) ∧ (-r ≤ f ∧ f ≤ r) ∧
      (-d ≤ f - e ∧ f - e ≤ d)) ↔
    a - b - min (2*r) d ≤ q ∧ q ≤ a - b + min (2*r) d := by
  have eq (x y : Rat) : x - y = q ↔ y - x = -q := by grind
  simp only [eq]
  rw [symmetricChange a b r d (-q) hr hd]
  grind

theorem dryingLoss (loss : Rat) :
    (∃ x y e f : Rat,
      x + e = 8 ∧ y + f = 153/20 ∧ x - y = loss ∧
      (-(1/4) ≤ e ∧ e ≤ 1/4) ∧ (-(1/4) ≤ f ∧ f ≤ 1/4) ∧
      (-(3/25) ≤ f - e ∧ f - e ≤ 3/25)) ↔
    23/100 ≤ loss ∧ loss ≤ 47/100 := by
  refine Iff.trans (symmetricLoss 8 (153/20) (1/4) (3/25) loss (by grind) (by grind)) ?_
  have h : min (2 * (1/4 : Rat)) (3/25) = 3/25 := by grind
  rw [h]
  grind
