import Change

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

#print axioms calibrationInterval
#print axioms symmetricChange
#print axioms symmetricLoss
