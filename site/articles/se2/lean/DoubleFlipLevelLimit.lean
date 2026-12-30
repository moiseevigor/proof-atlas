import SE2Conjugate.DoubleFlipPeriodRate
import SE2Conjugate.DoubleFlipMovingArc

noncomputable section
namespace DoubleFlip
open Real Set Filter JacobiConcrete
open scoped Topology

def movingLevel (k κ a t w : ℝ) :=
  (a/t+t^3*driftRemainder k κ a t w-movingArc k κ a t w) *
    reciprocalDrift (k^2+t^2*scaledModulus k κ a t w)

/-- Removing the singular drift and the central half-cell from the
reconstructed level gives the manuscript's first-order profile. -/
theorem moving_level_profile_limit {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (κ a w : ℝ)
    (hb : circleWidth k a w≠0) :
    let L := Floquet.length k
    Tendsto (fun t => (movingLevel k κ a t w-a/t/L+1/2)/t) (𝓝[≠] 0)
      (𝓝 (levelProfile k (sqrt (1-k^2)) κ (4*Floquet.E k/L) L a w)) := by
  intro L
  obtain ⟨center,rate⟩ := moving_arc_first hk κ a w hb
  have cr : ContinuousAt (fun t => driftRemainder k κ a t w) 0 := by
    unfold driftRemainder; fun_prop [continuous_sinc]
  exact period_level_limit hk center rate (moving_modulus_limit k κ a w hb) cr

end DoubleFlip
