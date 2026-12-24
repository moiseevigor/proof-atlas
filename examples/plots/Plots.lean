-- Partition a complete paired survey into the four possible recorded histories.
theorem netGain (both lost gained neither : Nat)
    (cohort : both + lost + gained + neither = 50)
    (first : both + lost = 30)
    (second : both + gained = 40) :
    gained = 10 + lost ∧ 10 ≤ gained ∧ gained ≤ 20 := by
  omega
