import Symmetry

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
