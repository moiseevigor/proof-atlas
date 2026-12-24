theorem middleOfTwins (p : Nat) (odd : p % 2 ≠ 0)
    (left : p % 3 ≠ 0) (right : (p + 2) % 3 ≠ 0) :
    (p + 1) % 6 = 0 := by
  rw [Nat.add_mod] at right
  have two := Nat.mod_mod_of_dvd p (show 2 ∣ 6 by decide)
  have three := Nat.mod_mod_of_dvd p (show 3 ∣ 6 by decide)
  rw [Nat.add_mod]
  have bound := Nat.mod_lt p (show 0 < 6 by decide)
  generalize p % 6 = r at *
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases h with h | h | h | h | h | h <;> subst r <;> omega
