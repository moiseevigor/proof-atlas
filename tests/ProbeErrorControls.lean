-- Independent arithmetic checks for examples/ProbeErrors.lean in integer tenths.
-- The two omitted-bound examples still satisfy the other bound.
example : ∃ a b : Int, (206-b).natAbs ≤ 2 ∧ ¬ a < b := by
  exact ⟨204,204,by decide⟩

example : ∃ a b : Int, (200-a).natAbs ≤ 2 ∧ ¬ a < b := by
  exact ⟨202,202,by decide⟩

-- The nominal comparison is sharp at the adverse ends of both intervals.
example : ∃ a b : Int, (200-a).natAbs ≤ 2 ∧ (206-b).natAbs ≤ 2 ∧ b-a = 2 := by
  exact ⟨202,204,by decide⟩

example (a b : Int) (ha : (200-a).natAbs ≤ 2) (hb : (206-b).natAbs ≤ 2) :
    2 ≤ b-a := by omega

-- At three tenths the two intervals overlap at a common endpoint.
example : ∃ a b : Int, (200-a).natAbs ≤ 3 ∧ (206-b).natAbs ≤ 3 ∧ a=b := by
  exact ⟨203,203,by decide⟩
