import Sensor

theorem pairFloor (x y : Nat) : accepted (min x y) ↔ accepted x ∧ accepted y := by
  exact Nat.le_min
