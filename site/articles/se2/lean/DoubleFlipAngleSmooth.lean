import SE2Conjugate.DoubleFlipAngleLift

noncomputable section
namespace DoubleFlip
open Real Set
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

@[local fun_prop] private theorem sinc_smooth_at (z : ℝ) : ContDiffAt ℝ 3 sinc z :=
  (sinc_analytic z).contDiffAt

/-- At opposite vertical endpoints the lift denominators are the two
nonzero sines. The regularity holds jointly in all chart parameters. -/
theorem moving_angles_smooth {k κ a t w : X → ℝ} {x : X}
    (sk : ContDiffAt ℝ 3 k x) (sκ : ContDiffAt ℝ 3 κ x) (sa : ContDiffAt ℝ 3 a x)
    (st : ContDiffAt ℝ 3 t x) (sw : ContDiffAt ℝ 3 w x)
    (hk : k x∈Ioo (0:ℝ) 1) (zero : t x=0) (width : circleWidth (k x) (a x) (w x)≠0) :
    ContDiffAt ℝ 3 (fun y => movingLower (k y) (κ y) (a y) (t y) (w y)) x ∧
    ContDiffAt ℝ 3 (fun y => movingUpper (k y) (κ y) (a y) (t y) (w y)) x := by
  let L := fun y => initialLeftSine (k y) (κ y) (t y)
  let R := fun y => initialRightSine (k y) (κ y) (t y)
  let φ := fun y => t y^2*w y/2
  have lp : ContDiffAt ℝ 3 L x := by unfold L initialLeftSine;fun_prop
  have rp : ContDiffAt ℝ 3 R x := by unfold R initialRightSine;fun_prop
  have sp : ContDiffAt ℝ 3 φ x := by unfold φ;fun_prop
  have nz : 1-k x^2 ≠ 0 := by nlinarith [hk.1,hk.2,mul_pos (sub_pos.mpr hk.2) (by linarith [hk.1] : 0<1+k x)]
  have shifted (S : X → ℝ) (hS : ContDiffAt ℝ 3 S x) (rad : 1-S x^2 ≠ 0) :
      ContDiffAt ℝ 3 (fun y => shiftedSine (S y) (φ y)) x := by
    have d : ContDiffAt ℝ 3 (fun y => circleSpeed (S y)) x :=
      (contDiffAt_const.sub (hS.pow 2)).sqrt rad
    unfold shiftedSine;fun_prop
  have l := shifted L lp (by simpa [L,initialLeftSine,zero] using nz)
  have r := shifted R rp (by simpa [R,initialRightSine,zero] using nz)
  have nc : -shiftedSine (L x) (φ x)≠0 := by simpa [L,φ,shiftedSine,initialLeftSine,zero] using hk.1.ne'
  have nr : shiftedSine (R x) (φ x)≠0 := by simpa [R,φ,shiftedSine,initialRightSine,zero] using hk.1.ne'
  have c := (moving_circle_smooth sk sκ sa st sw hk zero width).1
  have b : ContDiffAt ℝ 3 (fun y => scaledWidth (k y) (κ y) (a y) (t y) (w y)) x := by
    unfold scaledWidth;fun_prop
  exact ⟨contDiffAt_const.add (contDiff_arctan.contDiffAt.comp x ((st.mul c).div l.neg nc)),
    contDiffAt_const.sub (contDiff_arctan.contDiffAt.comp x ((st.mul (c.sub b)).div r nr))⟩

end DoubleFlip
