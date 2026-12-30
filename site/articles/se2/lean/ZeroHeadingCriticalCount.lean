import SE2Conjugate.ZeroWindingPhysical

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

/-- At a positive integer central threshold which is also a complementary
fold, the physical winding-zero fiber has exactly 4n−2 sources. -/
theorem critical_overlap_physical_count {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    let u := |y|/2
    let v := |x|/2
    let r := sqrt (u^2+v^2)
    r/(2*(K (v/r)-Floquet.E (v/r))) = n → criticalValue v n = u →
    {z | Winding.physicalWindingSource x y 0 0 z}.encard = ((4*n-2 : ℕ) : ℕ∞) := by
  intro u v r central fold
  have hu : 0 < u := half_pos (abs_pos.mpr hy)
  have hv : 0 < v := half_pos (abs_pos.mpr hx)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have maxEq := inverse_maximum_at_threshold hu hv h1 fold
  have count := physical_zero_count hx hy
  change _ = 1 + ((2*⌊r/(2*(K (v/r)-Floquet.E (v/r)))⌋₊+2*⌊inverseMaximum u v⌋₊
    -2*(if _ then 1 else 0)-(if _ then 1 else 0) : ℕ) : ℕ∞) at count
  rw [central,maxEq] at count
  simp only [Nat.floor_natCast,if_true] at count
  rw [count, ← Nat.cast_one (R := ℕ∞), ← Nat.cast_add]
  congr 1
  omega

end SE2Inverse.ZeroHeading
