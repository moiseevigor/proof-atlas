theorem sensitivity (d r : Nat) (allocation : d + r = 10) :
    (595 * (5010 + r) ≤ 200 * (14949 + d) ∧
      200 * (14949 + d) < 599 * (5010 + r)) ∧
    (597 * (5010 + r) ≤ 200 * (14949 + d) ↔ 9 ≤ d) := by
  constructor
  · omega
  · omega
