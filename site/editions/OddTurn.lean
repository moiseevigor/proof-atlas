import Collatz

theorem oddTurn : walk 12 2 = 3 ∧ walk 12 3 = 10 := by
  constructor <;> rfl
