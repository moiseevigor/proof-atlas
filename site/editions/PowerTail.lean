import WalkAppend

theorem powerTail (n a k : Nat) (hit : walk n a = 2 ^ k) : walk n (a + k) = 1 := by
  rw [walkAppend, hit, powersReachOne]
