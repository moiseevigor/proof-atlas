import ErrorModel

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
