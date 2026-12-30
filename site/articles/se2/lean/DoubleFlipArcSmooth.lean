import SE2Conjugate.DoubleFlipArcRate
import SE2Conjugate.UmbilicCoordinates

noncomputable section
namespace DoubleFlip
open Real Set JacobiConcrete SE2Inverse.Trial.Chart
open scoped ContDiff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Joint regularity of an elliptic arc between two moving angles. -/
theorem elliptic_arc_smooth {m l r : X → ℝ} {x : X}
    (sm : ContDiffAt ℝ 3 m x) (sl : ContDiffAt ℝ 3 l x) (sr : ContDiffAt ℝ 3 r x)
    (hm : m x ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ 3 (fun y => ellipticArc (m y) (l y) (r y)) x := by
  have hk : sqrt (m x) ∈ Ioo (0:ℝ) 1 :=
    ⟨sqrt_pos.2 hm.1, by nlinarith [sq_sqrt hm.1.le, hm.2]⟩
  have primitive (f : X → ℝ) (hf : ContDiffAt ℝ 3 f x) :
      ContDiffAt ℝ 3 (fun y => shortPrimitive (m y) (f y)) x := by
    obtain ⟨hF,hE⟩ := incomplete_integrals_smooth (z := (sqrt (m x), f x)) hk
    have pair := (sm.sqrt hm.1.ne').prodMk hf
    exact ((hF.sub hE).of_le (by decide : 3 ≤ (∞ : ℕ∞ω))).comp x pair
  exact (primitive r sr).sub (primitive l sl)

theorem moving_arc_modulus_interior {k t : ℝ} (M : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) (ht : t = 0) :
    k^2 + t^2*M ∈ Ioo (0:ℝ) 1 := by
  simp only [ht, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
  exact ⟨sq_pos_of_pos hk.1, by nlinarith [hk.1, hk.2, mul_pos (sub_pos.mpr hk.2) (by linarith [hk.1] : 0 < 1+k)]⟩

end DoubleFlip
