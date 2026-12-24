-- Temperatures and signed errors in tenths of a degree Celsius.
theorem warmingFromErrors (before after : Int) :
    let noonError := 200 - before
    let laterError := 206 - after
    noonError.natAbs ≤ 2 → laterError.natAbs ≤ 2 →
      before ≤ 202 ∧ 204 ≤ after ∧ before < after := by
  intro noonError laterError first second
  change (200-before).natAbs ≤ 2 at first
  change (206-after).natAbs ≤ 2 at second
  have early : before ≤ 202 := by omega
  have late : 204 ≤ after := by omega
  exact ⟨early, late, Int.lt_of_lt_of_le (Int.lt_of_le_of_lt early (by decide : (202 : Int) < 204)) late⟩
