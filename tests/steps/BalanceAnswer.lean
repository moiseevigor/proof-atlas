-- Units are grams. The order of the four witnesses is x, y, e, f.
theorem balanceAnswer :
    let x : Rat := 8
    let y : Rat := 753 / 100
    let e : Rat := 0
    let f : Rat := 3 / 25
    x + e = 8 ∧ y + f = 153/20 ∧ x - y = 47/100 ∧
    (-(1/4) ≤ e ∧ e ≤ 1/4) ∧ (-(1/4) ≤ f ∧ f ≤ 1/4) ∧
    (-(3/25) ≤ f - e ∧ f - e ≤ 3/25) := by grind
#print axioms balanceAnswer
