import SE2Conjugate.TargetArcDomain

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set

/-- On u>w this gives exactly the two open intervals printed for the
positive and negative arcs. -/
theorem signed_target_intervals {V w a u : ℝ} (hv : 1<V) (hw : 0<w) (uw : w<u)
    (ha : |a|<1) (an : a≠0) :
    targetModulus V w a u ∈ Ioo (cutoff w a) 1 ↔
      a ∈ Ioo (V*w/(u+w)) 1 ∨ a ∈ Ioo (-1) (-(V*w/(u-w))) := by
  rw [target_modulus_domain hv hw ha an (hw.trans uw)]
  have sum : 0<u+w := by linarith
  have diff := sub_pos.mpr uw
  have bounds := abs_lt.mp ha
  have vp := zero_lt_one.trans hv
  have neg := neg_neg_of_pos (div_pos (mul_pos vp hw) diff)
  have pos := div_pos (mul_pos vp hw) sum
  rcases lt_or_gt_of_ne an with h|h
  · rw [abs_of_neg h]
    constructor
    · intro H
      exact Or.inr ⟨bounds.1,lt_neg.mpr ((div_lt_iff₀ diff).mpr (by nlinarith))⟩
    · rintro (p|q)
      · linarith [p.1]
      · nlinarith [(div_lt_iff₀ diff).mp (lt_neg.mp q.2)]
  · rw [abs_of_pos h]
    constructor
    · intro H
      exact Or.inl ⟨(div_lt_iff₀ sum).mpr (by nlinarith),bounds.2⟩
    · rintro (p|q)
      · nlinarith [(div_lt_iff₀ sum).mp p.1]
      · linarith [q.2]

end SE2Inverse.SignedBranch
