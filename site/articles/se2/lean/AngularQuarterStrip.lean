import SE2Conjugate.AngularQuarterNeighborhood
import SE2Conjugate.AngularQuarterElementary

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology SE2Inverse.PairOrder

theorem angular_quarter_above {n : ℕ} (hn : 0<n) {m w : ℝ} (hw : 0<w)
    (floor : w^2/(1+w^2)<m) (top : m<1) : w<angularSlope n (sqrt m) (π/2) w := by
  rw [angular_quarter_value n hw floor top]
  exact (lt_div_iff₀ (sqrt_pos.mpr (sub_pos.mpr floor))).mpr (angular_positive_period_gap hn hw floor top)

/-- A single open neighborhood of the quarter turn excludes every
exterior sublevel throughout a compact set of admissible moduli. -/
theorem angular_quarter_strip {n : ℕ} (hn : 0<n) {w : ℝ} {M : Set ℝ} (hw : 0<w)
    (compact : IsCompact M) (inside : M ⊆ Ioo (w^2/(1+w^2)) 1) :
    ∀ᶠ A in 𝓝 (π/2), ∀ m ∈ M, w<angularSlope n (sqrt m) A w :=
  angular_uniform_of_quarter n hw compact inside
    (fun m hm => angular_quarter_above (m:=m) hn hw (inside hm).1 (inside hm).2)
end JacobiConcrete.HalfTurn
