import RungPower
import PowerTail

theorem rungReachesOne (k : Nat) : walk (rung k) (1 + (2 * k + 2)) = 1 := by
  have odd : rung k % 2 = 1 := by
    cases k <;> rw [rung] <;> omega
  apply powerTail
  change step (rung k) = _
  unfold step
  rw [if_neg (by omega), rungPower]
