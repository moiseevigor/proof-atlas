import PowerTail
import OddTurn

theorem twelveReachesOne : walk 12 9 = 1 := by
  have hit : walk 12 (3 + 2) = 2 ^ 4 := by
    rw [walkAppend, oddTurn.2]
    rfl
  exact powerTail 12 5 4 hit
