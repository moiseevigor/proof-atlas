-- Temperatures in tenths of a degree Celsius. Identity is an external premise.
theorem compareTemperatures (before after : Int) (sameSample : Prop)
    (_identity : sameSample) (first : before ≤ 202) (second : 204 ≤ after) : before < after :=
  Int.lt_of_lt_of_le (Int.lt_of_le_of_lt first (by decide : (202 : Int) < 204)) second
