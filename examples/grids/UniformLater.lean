by
  unfold atlasQuestion
  intro x y before early
  change before x < (if x = 0 then (204 : Int) else 204)
  split <;> omega
