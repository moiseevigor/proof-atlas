-- Private examiner check. x,y are masses in grams. e,f are displayed minus true mass.
theorem scaleTransfer {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] :
    (∀ x y e f : α, x+e = 8 → y+f = 153/20 →
      -3/25 ≤ f-e → f-e ≤ 3/25 → 23/100 ≤ x - y ∧ 1/5 ≤ x - y) ∧
    (∃ x y e f : α, x+e = 8 ∧ y+f = 153/20 ∧
      -1/4 ≤ e ∧ e ≤ 1/4 ∧ -1/4 ≤ f ∧ f ≤ 1/4 ∧
      -3/25 ≤ f-e ∧ f-e ≤ 3/25 ∧ x - y = 23/100) ∧
    (∀ x y e f : α, x+e = 8 → y+f = 153/20 →
      e ≤ 1/5 → -1/5 ≤ f → (-1/20) ≤ x - y) ∧
    (∃ x y e f : α, x+e = 8 ∧ y+f = 153/20 ∧
      -1/5 ≤ e ∧ e ≤ 1/5 ∧ -1/5 ≤ f ∧ f ≤ 1/5 ∧
      x - y = (-1/20) ∧ ¬ (0 < x - y)) ∧
    (∀ x y e f : α, x+e = 8 → y+f = 153/20 →
      e ≤ 2/25 → -2/25 ≤ f → 19/100 ≤ x - y ∧ 1/10 < x - y) ∧
    (∃ x y e f : α, x+e = 8 ∧ y+f = 153/20 ∧
      -2/25 ≤ e ∧ e ≤ 2/25 ∧ -2/25 ≤ f ∧ f ≤ 2/25 ∧
      -3/10 ≤ f-e ∧ f-e ≤ 3/10 ∧ x - y = 19/100) ∧
    (∀ x y e : α, x+e = 8 → y+e = 153/20 → x - y = 7/20) ∧
    (∃ u v g : α, u+g = 8 ∧ v+g = 153/20 ∧
      -2/5 ≤ g ∧ g ≤ 2/5 ∧ u - v = 7/20) := by
  constructor
  · intro x y e f hx hy hl hu
    grind
  constructor
  · refine ⟨197/25, 153/20, 3/25, 0, ?_⟩
    grind
  constructor
  · intro x y e f hx hy he hf
    grind
  constructor
  · refine ⟨39/5, 157/20, 1/5, -1/5, ?_⟩
    grind
  constructor
  · intro x y e f hx hy he hf
    grind
  constructor
  · refine ⟨198/25, 773/100, 2/25, -2/25, ?_⟩
    grind
  constructor
  · intro x y e hx hy
    grind
  refine ⟨8, 153/20, 0, ?_⟩
  grind
