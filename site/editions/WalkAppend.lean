import Collatz

theorem walkAppend (n a b : Nat) : walk n (a + b) = walk (walk n a) b := by
  induction a generalizing n with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add, walk, walk]
    exact ih (step n)
