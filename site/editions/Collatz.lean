def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

def walk (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => walk (step n) k

theorem powersReachOne (k : Nat) : walk (2 ^ k) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have half : step (2 ^ (k + 1)) = 2 ^ k := by
      rw [Nat.pow_succ]
      unfold step
      split <;> omega
    rw [walk, half, ih]
