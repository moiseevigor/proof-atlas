import ErrorModel

-- Apply the exact archived theorem to the simulated calibration and its boundary.
theorem calibrationInterval (q : Rat) :
    (∃ x y e f : Rat,
      x + e = 10 ∧ y + f = 53/5 ∧ y - x = q ∧
      (-1/5 ≤ e ∧ e ≤ 3/10) ∧ (-1/10 ≤ f ∧ f ≤ 2/5) ∧
      (-1/5 ≤ f - e ∧ f - e ≤ 3/20)) ↔
    9/20 ≤ q ∧ q ≤ 4/5 := by
  refine Iff.trans (possibleChange 10 (53/5) (-1/5) (3/10) (-1/10) (2/5) (-1/5) (3/20) q) ?_
  grind
