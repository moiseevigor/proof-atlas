import SE2Conjugate.DoubleFlipCurvature
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace DoubleFlip
open Filter
open scoped Topology

def circleWidth (k a w : ℝ) := 2*k-a*w/2
def cosineDifference (k d κ a w : ℝ) := (-4*k^2*κ+2*k*d*w)/circleWidth k a w
def leftCosineProfile (k d κ a w : ℝ) := (circleWidth k a w+cosineDifference k d κ a w)/2
def modulusProfile (k d κ a w : ℝ) := leftCosineProfile k d κ a w^2-k^2*(1-κ)^2-k*d*w
def levelProfile (k d κ β L a w : ℝ) :=
  (k*cosineDifference k d κ a w/d-a*β*modulusProfile k d κ a w/(2*d^2))/L

private def slopeConstant (k d κ a : ℝ) := 2*k^2*(2*d-κ*a)
private def uSlope (k d κ a w : ℝ) := slopeConstant k d κ a/(circleWidth k a w)^2
private def cSlope (k d κ a w : ℝ) := (-a/2+uSlope k d κ a w)/2
private def profileSlope (k d κ β L a w : ℝ) :=
  (k*uSlope k d κ a w/d-a*β*(2*leftCosineProfile k d κ a w*cSlope k d κ a w-k*d)/(2*d^2))/L

private theorem width_deriv (k a w : ℝ) : HasDerivAt (circleWidth k a) (-a/2) w := by
  apply ((hasDerivAt_id' w).const_mul a |>.div_const 2 |>.const_sub (2*k)).congr_deriv
  ring

private theorem profile_rates (k d κ a w : ℝ) (nz : circleWidth k a w≠0) :
    HasDerivAt (cosineDifference k d κ a) (uSlope k d κ a w) w ∧
    HasDerivAt (leftCosineProfile k d κ a) (cSlope k d κ a w) w := by
  have num := ((hasDerivAt_id' w).const_mul (2*k*d)).const_add (-4*k^2*κ)
  have U : HasDerivAt (cosineDifference k d κ a) (uSlope k d κ a w) w := by
    apply (num.div (width_deriv k a w) nz).congr_deriv
    unfold uSlope slopeConstant circleWidth
    ring
  exact ⟨U,((width_deriv k a w).add U).div_const 2⟩

private theorem profile_deriv (k d κ β L a w : ℝ) (nz : circleWidth k a w≠0) :
    HasDerivAt (levelProfile k d κ β L a) (profileSlope k d κ β L a w) w := by
  obtain ⟨U,C⟩ := profile_rates k d κ a w nz
  have M := (((C.pow 2).sub_const (k^2*(1-κ)^2)).sub ((hasDerivAt_id' w).const_mul (k*d)))
  apply ((((U.const_mul k).div_const d).sub ((M.const_mul (a*β)).div_const (2*d^2))).div_const L).congr_deriv
  unfold profileSlope; ring

/-- The angular derivative of the rescaled level profile at zero is the
critical quadratic multiplied by a positive factor for physical parameters. -/
theorem level_profile_first {k d L : ℝ} (hk : k≠0) (hd : d≠0) (hl : L≠0) (κ β a : ℝ) :
    HasDerivAt (levelProfile k d κ β L a) (k*critical d κ β a/(4*d^2*L)) 0 := by
  have nz : circleWidth k a 0≠0 := by simpa [circleWidth] using mul_ne_zero (by norm_num : (2:ℝ)≠0) hk
  apply (profile_deriv k d κ β L a 0 nz).congr_deriv
  simp [profileSlope,uSlope,cSlope,slopeConstant,leftCosineProfile,cosineDifference,circleWidth,critical]
  field_simp [hk,hd,hl]; ring

/-- The derivative of the actual first derivative of the profile at zero
is the full limiting cubic, before imposing any critical equation. -/
theorem level_profile_second {k d L : ℝ} (hk : k≠0) (hd : d≠0) (hl : L≠0) (κ β a : ℝ) :
    HasDerivAt (deriv (levelProfile k d κ β L a)) (curvature d κ β L a) 0 := by
  have nz : circleWidth k a 0≠0 := by simpa [circleWidth] using mul_ne_zero (by norm_num : (2:ℝ)≠0) hk
  apply HasDerivAt.congr_of_eventuallyEq _ (f:=profileSlope k d κ β L a)
  · filter_upwards [(width_deriv k a 0).continuousAt.eventually_ne nz] with w hw
    exact (profile_deriv k d κ β L a w hw).deriv
  have U' := (hasDerivAt_const (0:ℝ) (slopeConstant k d κ a)).div
    ((width_deriv k a 0).pow 2) (pow_ne_zero 2 nz)
  have C' := (profile_rates k d κ a 0 nz).2
  have C'' := (U'.const_add (-a/2)).div_const 2
  have M'' := (((C'.const_mul 2).mul C'').sub_const (k*d))
  apply ((((U'.const_mul k).div_const d).sub ((M''.const_mul (a*β)).div_const (2*d^2))).div_const L).congr_deriv
  simp [curvature,slopeConstant,cSlope,uSlope,leftCosineProfile,cosineDifference,circleWidth]
  field_simp [hk,hd,hl]; ring

end DoubleFlip
