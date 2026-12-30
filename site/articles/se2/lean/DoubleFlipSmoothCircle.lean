import SE2Conjugate.DoubleFlipMovingCircle
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
namespace DoubleFlip
open Real Set Filter
open scoped Topology ContDiff

theorem sinc_analytic (x : ℝ) : AnalyticAt ℝ sinc x := by
  by_cases hx : x=0
  · subst x
    rw [sinc_eq_dslope]
    obtain ⟨p,hp⟩ := (analyticAt_sin : AnalyticAt ℝ sin 0)
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · apply (analyticAt_sin.div analyticAt_id hx).congr
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (sinc_of_ne_zero hy).symm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
@[local fun_prop] private theorem smooth_sinc (z : ℝ) : ContDiffAt ℝ 3 sinc z :=
  (sinc_analytic z).contDiffAt

/-- Joint regularity at zero scale for any smooth choice of modulus,
offset, drift, scale and rescaled angle with nonzero limiting width. -/
theorem moving_circle_smooth {k κ a t w : X → ℝ} {x : X}
    (sk : ContDiffAt ℝ 3 k x) (sκ : ContDiffAt ℝ 3 κ x) (sa : ContDiffAt ℝ 3 a x)
    (st : ContDiffAt ℝ 3 t x) (sw : ContDiffAt ℝ 3 w x)
    (hk : k x∈Ioo (0:ℝ) 1) (zero : t x=0) (width : circleWidth (k x) (a x) (w x)≠0) :
    ContDiffAt ℝ 3 (fun y => scaledLeftCosine (k y) (κ y) (a y) (t y) (w y)) x ∧
    ContDiffAt ℝ 3 (fun y => scaledModulus (k y) (κ y) (a y) (t y) (w y)) x := by
  let l := fun y => initialLeftSine (k y) (κ y) (t y)
  let r := fun y => initialRightSine (k y) (κ y) (t y)
  have sl : ContDiffAt ℝ 3 l x := by unfold l initialLeftSine; fun_prop
  have sr : ContDiffAt ℝ 3 r x := by unfold r initialRightSine; fun_prop
  have nz : 1-k x^2 ≠ 0 := by nlinarith [hk.1,hk.2,mul_pos (sub_pos.mpr hk.2) (by linarith [hk.1] : 0<1+k x)]
  have dl : ContDiffAt ℝ 3 (fun y => circleSpeed (l y)) x := by
    unfold circleSpeed; apply ContDiffAt.sqrt (by fun_prop)
    simpa [l,initialLeftSine,zero] using nz
  have dr : ContDiffAt ℝ 3 (fun y => circleSpeed (r y)) x := by
    unfold circleSpeed; apply ContDiffAt.sqrt (by fun_prop)
    simpa [r,initialRightSine,zero] using nz
  have B : ContDiffAt ℝ 3 (fun y => scaledWidth (k y) (κ y) (a y) (t y) (w y)) x := by
    unfold scaledWidth; fun_prop
  have bn : scaledWidth (k x) (κ x) (a x) (t x) (w x)≠0 := by
    rw [zero,(scaled_rotation_bounds (k x) (κ x) (a x) 0 (w x)).1];exact width
  have D : ContDiffAt ℝ 3 (fun y => scaledSquareDifference (k y) (κ y) (t y) (w y)) x := by
    change ContDiffAt ℝ 3 (fun y => -4*k y^2*κ y*sinc (2*t y)*sinc (2*κ y*t y)*cos (t y^2*w y) +
      (r y*circleSpeed (r y)-l y*circleSpeed (l y))*w y*sinc (t y^2*w y)) x
    fun_prop
  have C : ContDiffAt ℝ 3 (fun y => scaledLeftCosine (k y) (κ y) (a y) (t y) (w y)) x :=
    (B.add (D.div B bn)).div_const 2
  refine ⟨C,?_⟩
  change ContDiffAt ℝ 3 (fun y => scaledLeftCosine (k y) (κ y) (a y) (t y) (w y)^2 -
    (k y*(1-κ y)*sinc ((1-κ y)*t y))^2 +
    (circleSpeed (l y)^2-l y^2)*(t y*w y/2*sinc (t y^2*w y/2))^2 +
    l y*circleSpeed (l y)*w y*sinc (t y^2*w y)) x
  fun_prop

end DoubleFlip
