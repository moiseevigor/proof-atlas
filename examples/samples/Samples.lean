-- Temperatures in tenths of a degree Celsius, indexed by sample.
theorem orderedReadings (x y : Nat) (before after : Nat → Int)
    (_label : x = y) (first : before x ≤ 202) (second : 204 ≤ after y) :
    before x < after y :=
  Int.lt_of_lt_of_le (Int.lt_of_le_of_lt first (by decide : (202 : Int) < 204)) second

theorem identifySample (x y : Nat) (before after : Nat → Int)
    (same : x = y) (rise : before x < after y) : before x < after x :=
  Eq.mpr (congrArg (fun i => before x < after i) same) rise

theorem sampleWarmed (x y : Nat) (before after : Nat → Int)
    (matched : x = y) (early : before x ≤ 202) (late : 204 ≤ after y) :
    before x < after x :=
  identifySample x y before after matched (orderedReadings x y before after matched early late)

theorem switchedSamples :
    ∃ (x y : Nat) (before after : Nat → Int),
      x ≠ y ∧ before x = 202 ∧ after y = 204 ∧ before x < after y ∧ after x < before x := by
  refine ⟨0, 1, fun _ => 202, fun i => if i = 0 then 201 else 204, ?_⟩
  decide
