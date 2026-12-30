import SE2Conjugate.SeamCuspCoefficient
import SE2Conjugate.TailQuadrature

noncomputable section
namespace JacobiConcrete.Seam
open Real Set Filter

/-- Long-branch quadrature and signed cosine in the frame rotated by α. -/
def longChartA (n : ℕ) (α m u : ℝ) :=
  ((n:ℝ)+1)*cellDrift m-shortIntegral (sin (α+u)) m-shortIntegral (sin (α-u)) m

def longChartB (α m u : ℝ) :=
  sqrt (m-sin (α+u)^2)-sqrt (m-sin (α-u)^2)

def longChartU (n : ℕ) (α m u : ℝ) := longChartA n α m u*cos u-longChartB α m u*sin u
def longChartV (n : ℕ) (α m u : ℝ) := longChartA n α m u*sin u+longChartB α m u*cos u

private theorem angular_quadrature {m a : ℝ} (hc : 0<cos a) (hm : sin a^2<m) :
    HasDerivAt (fun v => shortIntegral (sin v) m) (sin a^2/sqrt (m-sin a^2)) a := by
  have circ := sin_sq_add_cos_sq a
  have h := (signed_short_endpoint (by nlinarith [sq_pos_of_pos hc] : sin a^2<1) hm).comp a (hasDerivAt_sin a)
  apply h.congr_deriv
  unfold shortDensity
  rw [show 1-sin a^2=cos a^2 by linarith,sqrt_sq hc.le]
  field_simp [hc.ne']

private theorem angular_cosine {m a : ℝ} (hm : sin a^2<m) :
    HasDerivAt (fun v => sqrt (m-sin v^2)) (-(sin a*cos a)/sqrt (m-sin a^2)) a := by
  apply (((hasDerivAt_const a m).sub ((hasDerivAt_sin a).pow 2)).sqrt (sub_pos.mpr hm).ne').congr_deriv
  change (0-2*sin a^1*cos a)/(2*sqrt (m-sin a^2))=_
  ring

theorem long_chart_seam_tangent (n : ℕ) {α m : ℝ} (hc : 0<cos α) (hm : sin α^2<m) :
    HasDerivAt (longChartU n α m) 0 0 ∧ HasDerivAt (longChartV n α m)
      (longRadius n (sin α) m-2*sin α*cos α/sqrt (m-sin α^2)) 0 := by
  have plus : HasDerivAt (fun u : ℝ => α+u) 1 0 := (hasDerivAt_id' 0).const_add α
  have minus : HasDerivAt (fun u : ℝ => α-u) (-1) 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_sub α
  have dq := angular_quadrature hc hm
  have df := angular_cosine hm
  have atp : α+0=α := add_zero α
  have atm : α-0=α := sub_zero α
  have dA : HasDerivAt (longChartA n α m) 0 0 := by
    have d := ((hasDerivAt_const (0:ℝ) (((n:ℝ)+1)*cellDrift m)).sub
      ((atp.symm ▸ dq).comp 0 plus)).sub ((atm.symm ▸ dq).comp 0 minus)
    apply d.congr_deriv; ring
  have dB : HasDerivAt (longChartB α m) (-2*sin α*cos α/sqrt (m-sin α^2)) 0 := by
    apply (((atp.symm ▸ df).comp 0 plus).sub ((atm.symm ▸ df).comp 0 minus)).congr_deriv
    simp only [add_zero,sub_zero]; ring
  have a0 : longChartA n α m 0=longRadius n (sin α) m := by simp [longChartA,longRadius]; ring
  have b0 : longChartB α m 0=0 := by simp [longChartB]
  constructor
  · apply ((dA.mul (hasDerivAt_cos 0)).sub (dB.mul (hasDerivAt_sin 0))).congr_deriv
    simp [b0]
  · apply ((dA.mul (hasDerivAt_sin 0)).add (dB.mul (hasDerivAt_cos 0))).congr_deriv
    simp [a0]; ring

/-- Differentiate the actual u-slope of the explicit chart along the seam
with respect to squared modulus. -/
theorem long_chart_mixed_derivative (n : ℕ) {α m : ℝ} (ha : α∈Ioo 0 (π/2))
    (hm : m∈Ioo (sin α^2) 1) :
    HasDerivAt (fun M => deriv (longChartV n α M) 0)
      (deriv (longRadius n (sin α)) m+sin α*cos α/(sqrt (m-sin α^2))^3) m := by
  let s := sin α
  let c := cos α
  have hc : 0<c := cos_pos_of_mem_Ioo ⟨by linarith [ha.1,pi_pos],ha.2⟩
  have hs : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have hs1 : s<1 := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2).trans_eq sin_pi_div_two
  have rad : DifferentiableAt ℝ (longRadius n s) m :=
    ((drift_derivative ⟨(sq_nonneg s).trans_lt hm.1,hm.2⟩).const_mul ((n:ℝ)+1)).differentiableAt.sub
      (((short_modulus_derivative hs hs1 hm.1).const_mul 2).differentiableAt)
  have h := ((hasDerivAt_id' m).sub_const (s^2)).sqrt (sub_pos.mpr hm.1).ne'
  have hp := (sqrt_pos.mpr (sub_pos.mpr hm.1)).ne'
  have D := rad.hasDerivAt.sub ((hasDerivAt_const m (2*s*c)).div h hp)
  apply HasDerivAt.congr_of_eventuallyEq _ (f:=fun M => longRadius n s M-2*s*c/sqrt (M-s^2))
  · filter_upwards [Ioi_mem_nhds hm.1] with M hM
    exact (long_chart_seam_tangent n hc hM).2.deriv
  · apply D.congr_deriv
    change _=deriv (longRadius n s) m+s*c/sqrt (m-s^2)^3
    change sqrt (m-s^2)≠0 at hp
    field_simp [hp]; ring

private def q1 (m a : ℝ) := sin a^2/sqrt (m-sin a^2)
private def b1 (m a : ℝ) := -(sin a*cos a)/sqrt (m-sin a^2)

private theorem q1_derivative {m a : ℝ} (hm : sin a^2<m) :
    let s := sin a
    let c := cos a
    let h := sqrt (m-s^2)
    HasDerivAt (q1 m) (2*s*c/h+s^3*c/h^3) a := by
  intro s c h
  have hp : h≠0 := (sqrt_pos.mpr (sub_pos.mpr hm)).ne'
  apply (((hasDerivAt_sin a).pow 2).div (angular_cosine hm) hp).congr_deriv
  change (2*s^1*c*h-s^2*(-(s*c)/h))/h^2=_
  field_simp [hp]; ring

/-- Longitudinal angular curvature of the explicit chart at the singular
radius, before eliminating the squared modulus. -/
theorem long_chart_angular_curvature (n : ℕ) {α m : ℝ} (hc : 0<cos α) (hm : sin α^2<m)
    (sing : longRadius n (sin α) m=2*sin α*cos α/sqrt (m-sin α^2)) :
    HasDerivAt (deriv (longChartU n α m)) (-2*sin α*cos α*m/sqrt (m-sin α^2)^3) 0 := by
  let s := sin α
  let c := cos α
  let h := sqrt (m-s^2)
  have hp : h≠0 := (sqrt_pos.mpr (sub_pos.mpr hm)).ne'
  have h2 : h^2=m-s^2 := sq_sqrt (sub_nonneg.mpr hm.le)
  let A1 := fun u => -q1 m (α+u)+q1 m (α-u)
  let B1 := fun u => b1 m (α+u)+b1 m (α-u)
  let G := fun u => A1 u*cos u-longChartA n α m u*sin u-B1 u*sin u-longChartB α m u*cos u
  have plus (u : ℝ) : HasDerivAt (fun v => α+v) 1 u := (hasDerivAt_id' u).const_add α
  have minus (u : ℝ) : HasDerivAt (fun v => α-v) (-1) u := by simpa using (hasDerivAt_id' u).const_sub α
  have slopes (u : ℝ) (cp : 0<cos (α+u)) (cm : 0<cos (α-u))
      (sp : sin (α+u)^2<m) (sm : sin (α-u)^2<m) :
      HasDerivAt (longChartA n α m) (A1 u) u ∧ HasDerivAt (longChartB α m) (B1 u) u := by
    constructor
    · apply (((hasDerivAt_const u (((n:ℝ)+1)*cellDrift m)).sub
        ((angular_quadrature cp sp).comp u (plus u))).sub ((angular_quadrature cm sm).comp u (minus u))).congr_deriv
      dsimp [A1,q1]; ring
    · apply (((angular_cosine sp).comp u (plus u)).sub ((angular_cosine sm).comp u (minus u))).congr_deriv
      dsimp [B1,b1]; ring
  have cond : ∀ᶠ u in nhds (0:ℝ), (0<cos (α+u) ∧ 0<cos (α-u)) ∧
      (sin (α+u)^2<m ∧ sin (α-u)^2<m) := by
    have cp : Continuous (fun u : ℝ => cos (α+u)) := by fun_prop
    have cm : Continuous (fun u : ℝ => cos (α-u)) := by fun_prop
    have sp : Continuous (fun u : ℝ => sin (α+u)^2) := by fun_prop
    have sm : Continuous (fun u : ℝ => sin (α-u)^2) := by fun_prop
    exact ((continuousAt_const.eventually_lt cp.continuousAt (by simpa using hc)).and
      (continuousAt_const.eventually_lt cm.continuousAt (by simpa using hc))).and
      ((sp.continuousAt.eventually_lt continuousAt_const (by simpa using hm)).and
       (sm.continuousAt.eventually_lt continuousAt_const (by simpa using hm)))
  have eq : deriv (longChartU n α m) =ᶠ[nhds 0] G := by
    filter_upwards [cond] with u hu
    obtain ⟨da,db⟩ := slopes u hu.1.1 hu.1.2 hu.2.1 hu.2.2
    exact (((da.mul (hasDerivAt_cos u)).sub (db.mul (hasDerivAt_sin u))).congr_deriv (by dsimp [G]; ring)).deriv
  have dq := q1_derivative hm
  have dA1 : HasDerivAt A1 (-2*(2*s*c/h+s^3*c/h^3)) 0 := by
    apply ((((show α+0=α by ring).symm ▸ dq).comp 0 (plus 0)).neg.add
      (((show α-0=α by ring).symm ▸ dq).comp 0 (minus 0))).congr_deriv
    dsimp [s,c,h]; simp only [add_zero,sub_zero]; ring
  have db1 : DifferentiableAt ℝ (b1 m) α := by
    apply DifferentiableAt.div (by fun_prop) (angular_cosine hm).differentiableAt hp
  have dB1 : DifferentiableAt ℝ B1 0 :=
    ((show α+0=α by ring).symm ▸ db1).comp 0 (plus 0).differentiableAt |>.add
      (((show α-0=α by ring).symm ▸ db1).comp 0 (minus 0).differentiableAt)
  obtain ⟨dA,dB⟩ := slopes 0 (by simpa) (by simpa) (by simpa) (by simpa)
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  apply ((((dA1.mul (hasDerivAt_cos 0)).sub (dA.mul (hasDerivAt_sin 0))).sub
    (dB1.hasDerivAt.mul (hasDerivAt_sin 0))).sub (dB.mul (hasDerivAt_cos 0))).congr_deriv
  have a0 : longChartA n α m 0=longRadius n s m := by simp [longChartA,longRadius,s]; ring
  change longRadius n s m=2*s*c/h at sing
  simp only [sin_zero,cos_zero,mul_zero,mul_one,neg_zero,add_zero,zero_add,a0,sing,B1,b1,add_zero,sub_zero]
  change -2*(2*s*c/h+s^3*c/h^3)-2*s*c/h-(-(s*c)/h+ -(s*c)/h)-(-(s*c)/h+ -(s*c)/h)=-2*s*c*m/h^3
  field_simp [hp]
  linear_combination -2*s*c*h2

end JacobiConcrete.Seam
