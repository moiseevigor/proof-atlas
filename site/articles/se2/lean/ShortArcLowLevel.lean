import SE2Conjugate.ShortArcTail
import SE2Conjugate.LevelCount

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set JacobiConcrete

/-- Rotation into the trial axes preserves the target radius. -/
theorem short_arc_radius (I : Trial) {t : ℝ} (lo : -(π/2)<t/2) (hi : t/2<π/2) :
    let T := angleTrial I t
    Count.radius I=sqrt (T.A^2+T.B^2) := by
  intro T
  have axes := angle_trial_coordinates I lo hi
  unfold Count.radius
  congr 1
  rw [axes.2.2.1,axes.2.2.2]
  linear_combination -(I.x^2+I.y^2)*sin_sq_add_cos_sq (t/2)

/-- A signed upper bound on the axial displacement, a lower bound on
the residual, and absolute upper bounds on both axes give the low-level
alternative for the physical target. -/
theorem short_arc_low_level (I : Trial) {t : ℝ} (lo : -(π/2)<t/2) (hi : t/2<π/2)
    (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    let L := Seam.cellDrift T.m
    ∀ {a q l u v : ℝ}, T.A≤a → q≤T.residual adm → l≤L → |T.A|≤u → |T.B|≤v →
      2*(a-q)<l → sqrt (u^2+v^2)<l →
      I.slopeLevel T.z<1/2 ∧ Count.radius I<L := by
  intro T L a q l u v along residual drift au bv small near
  have pos : 0<L := (T.residual_range adm).1.trans (T.residual_range adm).2
  have lv : I.slopeLevel T.z=T.physicalLevel adm := by unfold Trial.slopeLevel;exact dif_pos adm
  constructor
  · rw [lv];apply (div_lt_iff₀ pos).mpr
    linarith
  · rw [short_arc_radius I lo hi]
    apply lt_of_le_of_lt (sqrt_le_sqrt ?_) (near.trans_le drift)
    rw [←sq_abs T.A,←sq_abs T.B]
    gcongr

/-- When twice the along-axis displacement is below the period drift,
positivity of the forward residual supplies the level test by itself. -/
theorem short_arc_low_without_integral (I : Trial) {t : ℝ} (lo : -(π/2)<t/2) (hi : t/2<π/2)
    (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    ∀ {a l u v : ℝ}, T.A≤a → l≤Seam.cellDrift T.m → |T.A|≤u → |T.B|≤v →
      2*a≤l → sqrt (u^2+v^2)<l →
      I.slopeLevel T.z<1/2 ∧ Count.radius I<Seam.cellDrift T.m := by
  intro T a l u v along drift au bv small near
  have pos := (T.residual_range adm).1
  apply short_arc_low_level I lo hi adm along (le_refl (T.residual adm)) drift au bv _ near
  linarith

/-- An elementary lower estimate for the actual forward residual. A uniform
positive upper speed on the arc can strengthen the estimate. -/
theorem short_arc_residual_lower {k a b d : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ab : a≤b)
    (cap : ∀ x∈Icc a b, speed k x≤d) :
    k^2*((sin a*cos a-sin b*cos b+b-a)/2)/d≤arcDisplacement k a b := by
  let f := fun x => k^2*sin x^2
  have cf : Continuous f := by unfold f;fun_prop
  have actual : Continuous (fun x => f x/speed k x) :=
    cf.div (speed_continuous k) (fun x => (speed_pos k hk.1 hk.2 x).ne')
  have lower := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) ab
    ((cf.div_const d).intervalIntegrable a b) (actual.intervalIntegrable a b)
    (fun x hx => div_le_div_of_nonneg_left (show 0≤f x by unfold f;positivity)
      (speed_pos k hk.1 hk.2 x) (cap x hx))
  rw [arc_density hk]
  dsimp only [f] at lower
  rwa [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_sin_sq] at lower

/-- The midpoint form used by the one-panel residual check. Here w is
any lower bound for k² sin² on the full arc. -/
theorem short_arc_midpoint_residual {k μ η w : ℝ} (hk : k∈Ioo (0:ℝ) 1) (he : 0≤η)
    (floor : ∀ x∈Icc (μ-η) (μ+η), w≤k^2*sin x^2) :
    k^2*(η-cos (2*μ)*sin (2*η)/2)/sqrt (1-w) ≤ arcDisplacement k (μ-η) (μ+η) := by
  have cap (x : ℝ) (hx : x∈Icc (μ-η) (μ+η)) : speed k x≤sqrt (1-w) := by
    unfold speed;apply sqrt_le_sqrt;linarith only [floor x hx]
  have H := short_arc_residual_lower hk (show μ-η≤μ+η by linarith) cap
  have trig : (sin (μ-η)*cos (μ-η)-sin (μ+η)*cos (μ+η)+(μ+η)-(μ-η))/2 =
      η-cos (2*μ)*sin (2*η)/2 := by
    rw [sin_sub,cos_sub,sin_add,cos_add,cos_two_mul,sin_two_mul]
    linear_combination (sin η*cos η)*(sin_sq_add_cos_sq μ)
  rwa [trig] at H

/-- Use the elementary integral estimate for the actual ordered endpoint
lifts to conclude both inequalities on the physical chart. -/
theorem short_arc_low_midpoint (I : Trial) {t : ℝ} (lo : -(π/2)<t/2) (hi : t/2<π/2)
    (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    let k := sqrt T.m
    ∀ {μ η w a l u v : ℝ}, let p := μ-η; let q := μ+η
      q-p∈Ioo 0 (2*π) →
      k*sin p=T.z/T.h → k*cos p=T.f → k*sin q=T.D/T.h → k*cos q=T.g →
      (∀ x∈Icc p q, w≤k^2*sin x^2) →
      T.A≤a → l≤Seam.cellDrift T.m → |T.A|≤u → |T.B|≤v →
      2*(a-T.m*(η-cos (2*μ)*sin (2*η)/2)/sqrt (1-w))<l →
      sqrt (u^2+v^2)<l →
      I.slopeLevel T.z<1/2 ∧ Count.radius I<Seam.cellDrift T.m := by
  intro T k μ η w a l u v p q span sa ca sb cb floor along drift au bv small near
  have pos : 0≤η := by have H := span.1; dsimp only [p,q] at H;linarith
  have bound := short_arc_midpoint_residual (T.modulus_mem adm) pos floor
  rw [←T.residual_of_lifts adm span sa ca sb cb,sq_sqrt adm.2.2.2.1.le] at bound
  exact short_arc_low_level I lo hi adm along bound drift au bv small near

end SE2Inverse.Trial.Chart
