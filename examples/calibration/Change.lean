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
