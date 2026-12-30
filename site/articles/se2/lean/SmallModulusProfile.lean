import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set

/-- At zero modulus both endpoints translate along the bisector. In its
rotated frame their coordinates are (z, ±sin η). -/
theorem limiting_bisector_coordinates {μ η : ℝ} (hm : sin μ≠0) (w : ℝ) :
    let z := cos η+w/(2*sin μ)
    ∀ e : ℝ, e^2=1 →
      cos μ*z-sin μ*(e*sin η)=cos (μ+e*η)+(cos μ/sin μ)*w/2 ∧
      sin μ*z+cos μ*(e*sin η)=sin (μ+e*η)+w/2 := by
  intro z e he
  rcases sq_eq_one_iff.mp he with rfl|rfl <;> dsimp only [z] <;>
    simp only [one_mul,neg_mul,cos_add,sin_add,cos_neg,sin_neg] <;>
    constructor <;> field_simp [hm] <;> ring

def limitCoordinate (μ η w : ℝ) := cos η+w/(2*sin μ)

def bisectorProfile (C s z : ℝ) := (C+s*z)/(z^2+s^2)-arctan (s/z)

/-- The desingularized level at m=0, using the two continuous endpoint
angles in the half-plane z>0. -/
def limitingLevel (μ η X w : ℝ) :=
  let z := limitCoordinate μ η w
  let δ := arctan (sin η/z)
  ((X+sin μ*sin η*w)/(z^2+sin η^2) -
    ∫ t in (μ-δ)..(μ+δ), sin t^2)/π

theorem limiting_level_profile {μ η X w : ℝ} (hm : sin μ≠0) (hz : 0<limitCoordinate μ η w) :
    π*limitingLevel μ η X w =
      bisectorProfile (X-2*sin μ^2*sin η*cos η) (sin η) (limitCoordinate μ η w) := by
  let z := limitCoordinate μ η w
  let δ := arctan (sin η/z)
  have Z : 0<z := hz
  have mass : 0<z^2+sin η^2 := by positivity
  have area : (∫ t in (μ-δ)..(μ+δ), sin t^2)=δ-cos (2*μ)*sin δ*cos δ := by
    rw [integral_sin_sq,sin_add,cos_add,sin_sub,cos_sub,cos_two_mul]
    linear_combination sin δ*cos δ*(sin_sq_add_cos_sq μ)
  have ratio : sin δ*cos δ=sin η*z/(z^2+sin η^2) := by
    have sn : sin δ=(sin η/z)*cos δ := by
      have t := tan_arctan (sin η/z)
      rw [tan_eq_sin_div_cos] at t
      exact (div_eq_iff (cos_arctan_pos _).ne').mp t
    rw [sn,mul_assoc,←sq,show cos δ^2=_ from cos_sq_arctan _]
    field_simp [Z.ne',mass.ne']
  change π*((_/(z^2+sin η^2)-(∫ t in (μ-δ)..(μ+δ), sin t^2))/π)=_
  rw [area]
  unfold bisectorProfile
  change _=(X-2*sin μ^2*sin η*cos η+sin η*z)/(z^2+sin η^2)-δ
  rw [mul_assoc (cos (2*μ)),ratio,cos_two_mul]
  have trans : 2*sin μ*(z-cos η)=w := by dsimp [z,limitCoordinate];field_simp [hm];ring
  field_simp [pi_ne_zero,mass.ne']
  grind only [sin_sq_add_cos_sq μ]

private theorem profile_rate {C s z : ℝ} (hz : 0<z) :
    HasDerivAt (bisectorProfile C s) (2*(s^3-C*z)/(z^2+s^2)^2) z := by
  have mass : 0<z^2+s^2 := by positivity
  have P := (((hasDerivAt_id' z).const_mul s).const_add C).div
    (((hasDerivAt_id' z).pow 2).add_const (s^2)) mass.ne'
  have Q := ((hasDerivAt_const z s).div (hasDerivAt_id' z) hz.ne').arctan
  apply (P.sub Q).congr_deriv
  dsimp;field_simp [hz.ne',mass.ne'];ring

/-- The derivative numerator is affine in the bisector coordinate. -/
theorem limiting_level_rate {μ η X w : ℝ} (hm : sin μ≠0) (hz : 0<limitCoordinate μ η w) :
    let z := limitCoordinate μ η w
    let C := X-2*sin μ^2*sin η*cos η
    HasDerivAt (limitingLevel μ η X)
      ((sin η^3-C*z)/(π*sin μ*(z^2+sin η^2)^2)) w := by
  intro z C
  have d : HasDerivAt (limitCoordinate μ η) (1/(2*sin μ)) w :=
    ((hasDerivAt_id' w).div_const _).const_add _
  have near : limitingLevel μ η X =ᶠ[nhds w] fun t => bisectorProfile C (sin η) (limitCoordinate μ η t)/π := by
    filter_upwards [d.continuousAt.eventually (Ioi_mem_nhds hz)] with t ht
    apply (eq_div_iff pi_ne_zero).2
    simpa only [mul_comm _ π] using limiting_level_profile (X:=X) hm ht
  apply (HasDerivAt.congr_of_eventuallyEq _ near)
  apply (((profile_rate (C:=C) (s:=sin η) hz).comp w d).div_const π).congr_deriv
  have mass : 0<z^2+sin η^2 := by change 0<limitCoordinate μ η w^2+sin η^2;positivity
  change (2*(sin η^3-C*z)/(z^2+sin η^2)^2*(1/(2*sin μ)))/π=_
  field_simp [hm,pi_ne_zero,mass.ne']

def criticalScale (μ η : ℝ) := tan η*(1-cos (2*μ)*cos η^2)

private theorem critical_scale_eq {μ η : ℝ} (c : 0<cos η) : criticalScale μ η=sin η^3/cos η+2*sin μ^2*sin η*cos η := by
  unfold criticalScale;rw [tan_eq_sin_div_cos,cos_two_mul]
  field_simp [c.ne'];grind only [sin_sq_add_cos_sq μ,sin_sq_add_cos_sq η]

/-- The unique critical scale at the central target is positive. -/
theorem limiting_critical_scale {μ η : ℝ} (hm : μ∈Ioo 0 π) (he : η∈Ioo 0 (π/2)) :
    0<criticalScale μ η ∧ ∀ X, deriv (limitingLevel μ η X) 0=0 ↔ X=criticalScale μ η := by
  have m := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have s := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2,pi_pos])
  have c := cos_pos_of_mem_Ioo (x:=η) ⟨by linarith [he.1,pi_pos],he.2⟩
  have center : limitCoordinate μ η 0=cos η := by simp [limitCoordinate]
  have coeff := critical_scale_eq (μ:=μ) c
  constructor
  · rw [coeff];positivity
  · intro X
    have d := (limiting_level_rate (X:=X) m.ne' (show 0<limitCoordinate μ η 0 by rwa [center])).deriv
    rw [d,center,coeff,div_eq_zero_iff]
    have nz : π*sin μ*(cos η^2+sin η^2)^2≠0 := by positivity
    rw [or_iff_left nz]
    constructor
    · intro H;field_simp [c.ne'];linarith only [H]
    · intro H;rw [H];field_simp [c.ne'];ring

/-- The critical height and the second derivative of the actual limiting
level as a function of the rescaled target coordinate w. -/
theorem limiting_critical_jet {μ η : ℝ} (hm : μ∈Ioo 0 π) (he : η∈Ioo 0 (π/2)) :
    let N := limitingLevel μ η (criticalScale μ η)
    N 0=(tan η-η)/π ∧
    HasDerivAt (deriv N) (-(sin η)^3/(2*π*sin μ^2*cos η)) 0 ∧
    -(sin η)^3/(2*π*sin μ^2*cos η)<0 := by
  intro N
  have sm := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have se := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2,pi_pos])
  have ce := cos_pos_of_mem_Ioo (x:=η) ⟨by linarith [he.1,pi_pos],he.2⟩
  let z := limitCoordinate μ η
  let C := criticalScale μ η-2*sin μ^2*sin η*cos η
  have cc : C=sin η^3/cos η := by dsimp [C];rw [critical_scale_eq ce];ring
  have center : z 0=cos η := by simp [z,limitCoordinate]
  have mass : z 0^2+sin η^2=1 := by rw [center,cos_sq_add_sin_sq]
  have base : 0<z 0 := center.symm ▸ ce
  have prof := limiting_level_profile (X:=criticalScale μ η) sm.ne' base
  change π*N 0=bisectorProfile C (sin η) (z 0) at prof
  have atan : arctan (sin η/cos η)=η := by
    rw [←tan_eq_sin_div_cos,arctan_tan (by linarith [he.1,pi_pos]) he.2]
  constructor
  · rw [bisectorProfile,mass,div_one,center,atan,cc] at prof
    apply (eq_div_iff pi_ne_zero).2
    rw [mul_comm,prof,tan_eq_sin_div_cos]
    field_simp [ce.ne'];linear_combination sin η*(sin_sq_add_cos_sq η)
  constructor
  · let D := fun w => π*sin μ*(z w^2+sin η^2)^2
    have dz : HasDerivAt z (1/(2*sin μ)) 0 := ((hasDerivAt_id' 0).div_const _).const_add _
    have dD := (((dz.pow 2).add_const (sin η^2)).pow 2).const_mul (π*sin μ)
    have nz : D 0≠0 := by dsimp [D];rw [mass];positivity
    have near : deriv N =ᶠ[nhds 0] fun w => (sin η^3-C*z w)/D w := by
      filter_upwards [dz.continuousAt.eventually (Ioi_mem_nhds base)] with w hw
      exact (limiting_level_rate (X:=criticalScale μ η) sm.ne' hw).deriv
    apply HasDerivAt.congr_of_eventuallyEq _ near
    apply ((((dz.const_mul C).const_sub (sin η^3)).div dD nz).congr_deriv)
    dsimp only [Pi.pow_apply]
    rw [mass,center,cc]
    field_simp [sm.ne',ce.ne',pi_ne_zero];ring
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos se 3)) (by positivity)

/-- The nonzero derivative with respect to the scaled target is the
transversality condition at the limiting root. -/
theorem limiting_scale_transversality {μ η : ℝ} (hm : μ∈Ioo 0 π) (he : η∈Ioo 0 (π/2)) (X : ℝ) :
    HasDerivAt (fun Y => deriv (limitingLevel μ η Y) 0)
      (-cos η/(π*sin μ)) X ∧ -cos η/(π*sin μ)<0 := by
  have sm := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have ce := cos_pos_of_mem_Ioo (x:=η) ⟨by linarith [he.1,pi_pos],he.2⟩
  have eq : (fun Y => deriv (limitingLevel μ η Y) 0)=
      (fun Y => (sin η^3-(Y-2*sin μ^2*sin η*cos η)*cos η)/(π*sin μ)) := by
    funext Y
    have H := (limiting_level_rate (X:=Y) sm.ne' (show 0<limitCoordinate μ η 0 by simpa [limitCoordinate] using ce)).deriv
    simpa only [limitCoordinate,zero_div,add_zero,cos_sq_add_sin_sq,one_pow,mul_one] using H
  rw [eq]
  refine ⟨?_,div_neg_of_neg_of_pos (neg_lt_zero.mpr ce) (mul_pos pi_pos sm)⟩
  apply (((((hasDerivAt_id' X).sub_const _).mul_const _).const_sub _).div_const _).congr_deriv
  ring

/-- On the half-plane containing the central target, the limiting
critical profile is strictly increasing before the center and strictly
decreasing after it, with no second stationary point on this chart. -/
theorem limiting_peak_sign {μ η w : ℝ} (hm : μ∈Ioo 0 π) (he : η∈Ioo 0 (π/2))
    (hz : 0<limitCoordinate μ η w) :
    let N := limitingLevel μ η (criticalScale μ η)
    (0<deriv N w ↔ w<0) ∧ (deriv N w<0 ↔ 0<w) ∧ (deriv N w=0 ↔ w=0) := by
  intro N
  have sm := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have se := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2,pi_pos])
  have ce := cos_pos_of_mem_Ioo (x:=η) ⟨by linarith [he.1,pi_pos],he.2⟩
  let z := limitCoordinate μ η w
  have H := (limiting_level_rate (X:=criticalScale μ η) sm.ne' hz).deriv
  let K := sin η^3/(2*cos η*sin μ)/(π*sin μ*(z^2+sin η^2)^2)
  have kp : 0<K := by dsimp [K];positivity
  have E : deriv N w= -w*K := by
    rw [show deriv N w=_ from H,critical_scale_eq ce]
    have mass : 0<z^2+sin η^2 := by positivity
    change (sin η^3-(sin η^3/cos η+2*sin μ^2*sin η*cos η-2*sin μ^2*sin η*cos η)*z)/(π*sin μ*(z^2+sin η^2)^2)=_
    have shift : 2*sin μ*(z-cos η)=w := by dsimp [z,limitCoordinate];field_simp [sm.ne'];ring
    conv_rhs => rw [←shift]
    dsimp only [K]
    field_simp [ce.ne',sm.ne',mass.ne',pi_ne_zero]
    ring
  rw [E]
  constructor
  · exact (mul_pos_iff_of_pos_right kp).trans neg_pos
  constructor
  · constructor
    · intro h;by_contra! contra;exact (not_lt_of_ge (mul_nonneg (neg_nonneg.mpr contra) kp.le)) h
    · intro h;exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr h) kp
  · simp [kp.ne']

end JacobiConcrete.FirstCaustic
