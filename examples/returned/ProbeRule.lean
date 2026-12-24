-- Temperatures and absolute error limits are integer tenths of a degree Celsius.
theorem separatedReadings (a b : Int) (r : Nat) (gap : a + 2*r < b) :
    ∀ x y : Int, (a-x).natAbs ≤ r → (b-y).natAbs ≤ r →
      x < y := by
  intro x y first second
  omega

theorem afternoonRise :
    ∀ before after : Int, (200-before).natAbs ≤ 2 → (206-after).natAbs ≤ 2 →
      before < after :=
  separatedReadings 200 206 2 (by decide)
