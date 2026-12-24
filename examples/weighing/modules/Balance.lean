import Loss
import Width

theorem dryingLoss (loss : Rat) :
    (∃ x y e f : Rat,
      x + e = 8 ∧ y + f = 153/20 ∧ x - y = loss ∧
      (-(1/4) ≤ e ∧ e ≤ 1/4) ∧ (-(1/4) ≤ f ∧ f ≤ 1/4) ∧
      (-(3/25) ≤ f - e ∧ f - e ≤ 3/25)) ↔
    23/100 ≤ loss ∧ loss ≤ 47/100 := by
  refine Iff.trans (symmetricLoss 8 (153/20) (1/4) (3/25) loss (by grind) (by grind)) ?_
  have h : min (2 * (1/4 : Rat)) (3/25) = 3/25 := widthLimit
  rw [h]
  grind
