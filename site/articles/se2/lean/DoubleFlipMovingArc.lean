import SE2Conjugate.DoubleFlipArcRate
import SE2Conjugate.DoubleFlipAngleLift

noncomputable section
namespace DoubleFlip
open Real Set JacobiConcrete

def movingArc (k κ a t w : ℝ) :=
  ellipticArc (k^2+t^2*scaledModulus k κ a t w)
    (movingLower k κ a t w) (movingUpper k κ a t w)

/-- The finite-scale elliptic arc starts at half the cell drift. Its
first scale derivative gives the residual term in the level profile. -/
theorem moving_arc_first {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (κ a w : ℝ)
    (hb : circleWidth k a w≠0) :
    movingArc k κ a 0 w=Floquet.length k/2 ∧
    HasDerivAt (fun t => movingArc k κ a t w)
      (-k*cosineDifference k (sqrt (1-k^2)) κ a w/sqrt (1-k^2)) 0 := by
  let m := fun t => k^2+t^2*scaledModulus k κ a t w
  have m0 : m 0=k^2 := by simp [m]
  have l0 : movingLower k κ a 0 w= -π/2 := by simp [movingLower,lowerAngle]
  have r0 : movingUpper k κ a 0 w= π/2 := by simp [movingUpper,upperAngle]
  have sm := (moving_circle_smooth (k:=fun _ : ℝ => k) (κ:=fun _ => κ) (a:=fun _ => a)
    (t:=id) (w:=fun _ => w) contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id
    contDiffAt_const hk rfl hb).2
  have dm : HasDerivAt m 0 0 := by
    have d := (((hasDerivAt_id (0:ℝ)).pow 2).mul (sm.differentiableAt (by decide)).hasDerivAt).const_add (k^2)
    simpa [m,id_eq] using d
  have rates := moving_angle_rates hk κ a w hb
  constructor
  · change ellipticArc (m 0) _ _=_
    rw [m0,l0,r0,elliptic_arc_center hk.1]
  · apply (elliptic_arc_rate hk m0 l0 r0 dm rates.1 rates.2).congr_deriv
    unfold leftCosineProfile
    field_simp [hk.1.ne'] <;> ring

end DoubleFlip
