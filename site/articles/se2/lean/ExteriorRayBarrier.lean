import SE2Conjugate.ExteriorTargetGap
import SE2Conjugate.PhysicalRotatingBarrier

namespace SE2Inverse.Separatrix
open Real

/-- Both exclusions at the physical exterior ray for either heading sign. -/
theorem exterior_target_source_exclusions {α θ R : ℝ} (ha : |α| < π/2) (ht : |θ| < π)
    (exterior : π/2 < |α-θ|) :
    let h := θ/2
    let u := cos (α-h)/(2*cos h)
    let v := -sin (α-h)/(2*cos h)
    let W := tan h
    let z := planeChart W (R*sin α,-R*cos α)
    |W|/(|W*v|-|u|)≤R → (¬ ∃ x : Source, x.reaches z.1 z.2 W) ∧
      ∀ (J : JacobiCore) (σ ψ t : ℝ), σ^2=1 → 0<t → J.halfAngleTarget σ ψ t≠(z,W) := by
  intro h u v W z large
  obtain ⟨hw,below⟩ := exterior_target_below_height ha ht exterior large
  constructor
  · rintro ⟨x,hx⟩
    exact below.ne (source_on_graph hw hx)
  · intro J σ ψ t sign time hit
    have barrier := J.physical_rotating_barrier σ ψ t sign time
    dsimp only at barrier
    rw [hit] at barrier
    exact below.asymm (barrier hw)

end SE2Inverse.Separatrix
