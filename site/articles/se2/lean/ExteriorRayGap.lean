import SE2Conjugate.RadialMinimum

namespace SE2Inverse.Separatrix
open Real

/-- At the gap radius itself the ray already lies strictly below the
separatrix height. The strictness comes from its global lower line. -/
theorem exterior_ray_below_height {u v W R : ℝ} (hw : W≠0)
    (gap : 0 < |W*v|-|u|) (large : |W|/(|W*v|-|u|)≤R) :
    |R*u| < height (R*v) |W| (abs_pos.mpr hw) := by
  have w := abs_pos.mpr hw
  have r := (div_pos w gap).trans_le large
  have bound := (div_le_iff₀ gap).mp large
  have lower := ray_height_lower_line (V:=|R*v|) w
  have even : height |R*v| |W| w=height (R*v) |W| w := by
    rcases le_or_gt 0 (R*v) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,height_even]
  rw [even,abs_mul,abs_of_pos r] at lower
  rw [abs_mul] at bound
  rw [abs_mul,abs_of_pos r]
  linarith only [lower,bound]

end SE2Inverse.Separatrix
