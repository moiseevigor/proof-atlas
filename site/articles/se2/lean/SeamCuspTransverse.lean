import SE2Conjugate.SeamCuspChart
import SE2Conjugate.MaxwellJoin

noncomputable section
namespace JacobiConcrete.Seam
open Real Set Filter

private def g (m a : ℝ) := sin a/sqrt (m-sin a^2)
private def gSlope (m a : ℝ) := m*cos a/sqrt (m-sin a^2)^3

private theorem height_derivative {m a : ℝ} (hm : sin a^2<m) :
    HasDerivAt (fun v => sqrt (m-sin v^2)) (-(sin a*cos a)/sqrt (m-sin a^2)) a := by
  apply (((hasDerivAt_const a m).sub ((hasDerivAt_sin a).pow 2)).sqrt (sub_pos.mpr hm).ne').congr_deriv
  change (0-2*sin a^1*cos a)/(2*sqrt (m-sin a^2))=_
  ring

private theorem g_derivative {m a : ℝ} (hm : sin a^2<m) :
    HasDerivAt (g m) (gSlope m a) a := by
  let h := sqrt (m-sin a^2)
  have hp : h≠0 := (sqrt_pos.mpr (sub_pos.mpr hm)).ne'
  apply ((hasDerivAt_sin a).div (height_derivative hm) hp).congr_deriv
  change (cos a*h-sin a*(-(sin a*cos a)/h))/h^2=m*cos a/h^3
  field_simp [hp]
  have h2 : h^2=m-sin a^2 := sq_sqrt (sub_nonneg.mpr hm.le)
  linear_combination cos a*h2

private theorem g_second {m a : ℝ} (hm : sin a^2<m) :
    let h := sqrt (m-sin a^2)
    HasDerivAt (gSlope m) (-m*sin a/h^3+3*m*sin a*cos a^2/h^5) a := by
  intro h
  have hp : h≠0 := (sqrt_pos.mpr (sub_pos.mpr hm)).ne'
  apply (((hasDerivAt_cos a).const_mul m).div ((height_derivative hm).pow 3) (pow_ne_zero 3 hp)).congr_deriv
  change ((m*(-sin a))*h^3-m*cos a*(3*h^2*(-(sin a*cos a)/h)))/(h^3)^2=_
  field_simp [hp]; ring

private theorem quad {m a : ℝ} (hc : 0<cos a) (hm : sin a^2<m) :
    HasDerivAt (fun v => shortIntegral (sin v) m) (sin a^2/sqrt (m-sin a^2)) a := by
  apply ((signed_short_endpoint (by nlinarith [sin_sq_add_cos_sq a,sq_pos_of_pos hc] : sin a^2<1) hm).comp a (hasDerivAt_sin a)).congr_deriv
  unfold shortDensity
  rw [show 1-sin a^2=cos a^2 by linarith [sin_sq_add_cos_sq a],sqrt_sq hc.le]
  field_simp [hc.ne']

/-- In the rotated frame the angular derivative of V equals U minus a
symmetric sum of two elementary endpoint terms. -/
theorem long_transverse_slope (n : ℕ) {α m u : ℝ}
    (cp : 0<cos (α+u)) (cm : 0<cos (α-u))
    (sp : sin (α+u)^2<m) (sm : sin (α-u)^2<m) :
    HasDerivAt (longChartV n α m) (longChartU n α m u-
      cos α*(sin (α+u)/sqrt (m-sin (α+u)^2)+sin (α-u)/sqrt (m-sin (α-u)^2))) u := by
  have plus := (hasDerivAt_id' u).const_add α
  have minus := (hasDerivAt_id' u).const_sub α
  have dA := ((hasDerivAt_const u (((n:ℝ)+1)*cellDrift m)).sub
    ((quad cp sp).comp u plus)).sub ((quad cm sm).comp u minus)
  have dB := ((height_derivative sp).comp u plus).sub ((height_derivative sm).comp u minus)
  apply ((dA.mul (hasDerivAt_sin u)).add (dB.mul (hasDerivAt_cos u))).congr_deriv
  change ((0-_ * 1-_ * (-1))*sin u+longChartA n α m u*cos u)+
    ((_*1-_* (-1))*cos u+longChartB α m u*(-sin u))=_
  have p := cos_sub (α+u) u
  rw [add_sub_cancel_right] at p
  have q := cos_add (α-u) u
  rw [sub_add_cancel] at q
  unfold longChartU
  linear_combination (sin (α+u)/sqrt (m-sin (α+u)^2))*p +
    (sin (α-u)/sqrt (m-sin (α-u)^2))*q

theorem long_chart_transverse_cubic (n : ℕ) {α m : ℝ} (hc : 0<cos α) (hm : sin α^2<m)
    (sing : longRadius n (sin α) m=2*sin α*cos α/sqrt (m-sin α^2)) :
    HasDerivAt (deriv (deriv (longChartV n α m))) (-6*sin α*cos α^3*m/sqrt (m-sin α^2)^5) 0 := by
  let U := longChartU n α m
  let c := cos α
  let h := sqrt (m-sin α^2)
  let G := fun u => U u-c*(g m (α+u)+g m (α-u))
  let D := fun u => deriv U u-c*(gSlope m (α+u)-gSlope m (α-u))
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
  have eq : deriv (longChartV n α m) =ᶠ[nhds 0] G := by
    filter_upwards [cond] with u hu
    exact (long_transverse_slope n hu.1.1 hu.1.2 hu.2.1 hu.2.2).deriv
  have eq2 : deriv G =ᶠ[nhds 0] D := by
    filter_upwards [cond] with u hu
    have plus := (hasDerivAt_id' u).const_add α
    have minus := (hasDerivAt_id' u).const_sub α
    have dA := ((hasDerivAt_const u (((n:ℝ)+1)*cellDrift m)).sub
      ((quad hu.1.1 hu.2.1).comp u plus)).sub ((quad hu.1.2 hu.2.2).comp u minus)
    have dB := ((height_derivative hu.2.1).comp u plus).sub ((height_derivative hu.2.2).comp u minus)
    have dU : DifferentiableAt ℝ U u := ((dA.mul (hasDerivAt_cos u)).sub (dB.mul (hasDerivAt_sin u))).differentiableAt
    have d := dU.hasDerivAt.sub ((((g_derivative hu.2.1).comp u plus).add ((g_derivative hu.2.2).comp u minus)).const_mul c)
    exact (d.congr_deriv (by dsimp only [D]; ring)).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ (eq.deriv.trans eq2)
  have p : α+0=α := add_zero α
  have q : α-0=α := sub_zero α
  have dd := g_second hm
  have d := (((p.symm ▸ dd).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add α)).sub
    ((q.symm ▸ dd).comp 0 ((hasDerivAt_id' (0:ℝ)).const_sub α))).const_mul c
  apply ((long_chart_angular_curvature n hc hm sing).sub d).congr_deriv
  simp only [add_zero,sub_zero]
  dsimp only [c]
  ring

/-- At the actual period-n transition the cubic combination formed from
the derivatives of the explicit chart is negative and its unfolding slope
is positive. -/
theorem long_transition_chart_criterion (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    let m := (maxwellTransition n α)^2
    let A := deriv (longRadius n (sin α)) m
    let Uuu := deriv (deriv (longChartU n α m)) 0
    let Vuuu := deriv (deriv (deriv (longChartV n α m))) 0
    let Vum := deriv (fun M => deriv (longChartV n α M) 0) m
    Vuuu-3*Vum*Uuu/A<0 ∧ 0<Vum/A := by
  intro m A Uuu Vuuu Vum
  have hc : 0<cos α := cos_pos_of_mem_Ioo ⟨by linarith [ha.1,pi_pos],ha.2⟩
  have hs := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  obtain ⟨dom,eq,_⟩ := maxwell_long_equation n ha
  have hk := (maxwell_transition_spec n ha).1
  have sk := (sq_lt_sq₀ hs.le hk.1.le).mp dom.1
  have sign := (long_cusp_reduced_cubic n hk hs sk).2
  have cs : sqrt (1-sin α^2)=cos α := by
    rw [show 1-sin α^2=cos α^2 by linarith [sin_sq_add_cos_sq α],sqrt_sq hc.le]
  dsimp only [Vuuu,Vum,Uuu]
  rw [(long_chart_transverse_cubic n hc dom.1 eq).deriv,
    (long_chart_angular_curvature n hc dom.1 eq).deriv,(long_chart_mixed_derivative n ha dom).deriv]
  simpa only [cs] using sign

end JacobiConcrete.Seam
