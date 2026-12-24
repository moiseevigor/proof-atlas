-- Private arithmetic checks for the four stability questions, in degrees Celsius.
theorem stabilityAnswers {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] :
    (∀ e f : α, 203/10 + e = 20 → 203/10 + f = 103/5 →
      f - e = 3/5 ∧ 1/10 < f - e) ∧
    (∃ x y e f : α, x + e = 20 ∧ y + f = 103/5 ∧
      -3/10 ≤ e ∧ e ≤ 3/10 ∧ -3/10 ≤ f ∧ f ≤ 3/10 ∧
      -1/10 ≤ f - e ∧ f - e ≤ 1/10 ∧
      x = 203/10 ∧ y = 104/5 ∧ 101/5 < x ∧ y - x = 1/2) ∧
    (∀ x y e f : α, x + e = 20 → y + f = 103/5 →
      f - e ≤ 9/20 → 3/20 ≤ y - x) ∧
    (∃ x y e f : α, x + e = 20 ∧ y + f = 103/5 ∧
      -3/10 ≤ e ∧ e ≤ 3/10 ∧ -3/10 ≤ f ∧ f ≤ 3/10 ∧
      -9/20 ≤ f - e ∧ f - e ≤ 9/20 ∧ y - x = 3/20 ∧ y - x < 1/5) ∧
    (∀ x y e : α, x + e = 20 → y + e = 103/5 → y - x = 3/5) := by
  constructor
  · intro e f he hf
    grind
  constructor
  · refine ⟨203/10, 104/5, -3/10, -1/5, ?_⟩
    grind
  constructor
  · intro x y e f hx hy hd
    grind
  constructor
  · refine ⟨203/10, 409/20, -3/10, 3/20, ?_⟩
    grind
  intro x y e hx hy
  grind
