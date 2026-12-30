import Collatz

def rung : Nat → Nat
  | 0 => 1
  | k + 1 => 4 * rung k + 1

theorem rungPower (k : Nat) : 3 * rung k + 1 = 2 ^ (2 * k + 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rung, show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by omega,
        Nat.pow_add, show 2 ^ 2 = 4 by rfl]
    omega
