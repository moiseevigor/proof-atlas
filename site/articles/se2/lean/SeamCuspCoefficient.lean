import SE2Conjugate.SeamUpper

noncomputable section
namespace JacobiConcrete.Seam
open Real Set

private def cuspPrimitive (k x : ℝ) :=
  x*sqrt (1-x^2)/sqrt (k^2-x^2)-secondIntegral k (arcsin (x/k))

private theorem primitive_slope {k x : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hx : |x|<k) :
    HasDerivAt (cuspPrimitive k) ((-2*(1-k^2))*slopeDensity (k^2) x) x := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have hp := hk.1
  have lo : -1<x/k := (lt_div_iff₀ hp).mpr (by linarith)
  have hi : x/k<1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hh : 0<k^2-x^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0<k+x)]
  have hc : 0<1-x^2 := by nlinarith [hk.2]
  let c := sqrt (1-x^2)
  let h := sqrt (k^2-x^2)
  have cp : 0<c := sqrt_pos.mpr hc
  have ht : 0<h := sqrt_pos.mpr hh
  have hroot : h=k*sqrt (1-(x/k)^2) := by
    dsimp [h]; rw [show k^2-x^2=k^2*(1-(x/k)^2) by field_simp, sqrt_mul (sq_nonneg k),sqrt_sq hp.le]
  have sp : speed k (arcsin (x/k))=c := by
    unfold speed; rw [sin_arcsin lo.le hi.le,← mul_pow,show k*(x/k)=x by field_simp]
  have E := (hasDerivAt_secondIntegral k _).comp x
    ((hasDerivAt_arcsin lo.ne' hi.ne).comp x ((hasDerivAt_id x).div_const k))
  have E' : HasDerivAt (fun y => secondIntegral k (arcsin (y/k))) (c/h) x := by
    apply E.congr_deriv
    simp only [Function.comp_apply,id_eq]
    rw [sp,hroot]; field_simp
  have D := (hasDerivAt_id' x).pow 2
  have dc := ((hasDerivAt_const x (1:ℝ)).sub D).sqrt hc.ne'
  have dh := ((hasDerivAt_const x (k^2)).sub D).sqrt hh.ne'
  apply ((((hasDerivAt_id' x).mul dc).div dh ht.ne').sub E').congr_deriv
  unfold slopeDensity
  change ((1*c+x*((0-2*x^1*1)/(2*c)))*h-x*c*((0-2*x^1*1)/(2*h)))/h^2-c/h=
    (-2*(1-k^2))*(-(x^2/(2*c*h^3)))
  field_simp [cp.ne',ht.ne']
  have c2 : c^2=1-x^2 := sq_sqrt hc.le
  have h2 : h^2=k^2-x^2 := sq_sqrt hh.le
  ring_nf
  simp only [c2,h2]
  ring

/-- Integration of the boundary derivative computes the incomplete elliptic
contribution to the squared-modulus slope of the short quadrature. -/
theorem cusp_slope_identity {k s : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : 0<s) (sk : s<k) :
    (-2*(1-k^2))*deriv (shortIntegral s) (k^2) =
      s*sqrt (1-s^2)/sqrt (k^2-s^2)-secondIntegral k (arcsin (s/k)) := by
  have dom (x : ℝ) (hx : x∈uIcc 0 s) : |x|<k := by
    rw [uIcc_of_le hs.le] at hx
    rw [abs_of_nonneg hx.1]; exact hx.2.trans_lt sk
  have cont : ContinuousOn (fun x => (-2*(1-k^2))*slopeDensity (k^2) x) (uIcc 0 s) := by
    intro x hx
    have ax := abs_lt.mp (dom x hx)
    have hh : 0<k^2-x^2 := by nlinarith [mul_pos (sub_pos.mpr ax.2) (by linarith [ax.1] : 0<k+x)]
    have hc : 0<1-x^2 := by nlinarith [hk.1,hk.2]
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_const.mul
    unfold slopeDensity
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).neg
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => primitive_slope hk (dom x hx)) cont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at H
  rw [(short_modulus_derivative hs (sk.trans hk.2) (sq_lt_sq₀ hs.le hk.1.le |>.mpr sk)).deriv]
  simpa [cuspPrimitive,secondIntegral_zero] using H

/-- The gap controlling the cusp cubic is strictly negative. This identity
uses the actual derivative of the long radius and holds in every period. -/
theorem long_cusp_slope_gap (n : ℕ) {k s : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : 0<s) (sk : s<k) :
    let h := sqrt (k^2-s^2)
    let A := deriv (longRadius n s) (k^2)
    s*sqrt (1-s^2)/h-(1-k^2)*A=
        secondIntegral k (arcsin (s/k))-2*((n:ℝ)+1)*Floquet.E k ∧
      s*sqrt (1-s^2)/h < (1-k^2)*A := by
  intro h A
  have kk : k^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hk.1,by nlinarith [hk.1,hk.2]⟩
  have sm := (sq_lt_sq₀ hs.le hk.1.le).mpr sk
  have H := ((drift_derivative kk).const_mul ((n:ℝ)+1)).sub
    ((short_modulus_derivative hs (sk.trans hk.2) sm).differentiableAt.hasDerivAt.const_mul 2)
  have eq := H.deriv
  rw [sqrt_sq hk.1.le] at eq
  change A=((n:ℝ)+1)*(2*Floquet.E k/(1-k^2))-2*deriv (shortIntegral s) (k^2) at eq
  have I := cusp_slope_identity hk hs sk
  change _=s*sqrt (1-s^2)/h-_ at I
  have id : s*sqrt (1-s^2)/h-(1-k^2)*A=
      secondIntegral k (arcsin (s/k))-2*((n:ℝ)+1)*Floquet.E k := by
    rw [eq]
    have cancel := div_mul_cancel₀ (2*Floquet.E k) (sub_pos.mpr kk.2).ne'
    linear_combination -I - ((n:ℝ)+1)*cancel
  refine ⟨id,?_⟩
  have mono : StrictMono (secondIntegral k) := strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_secondIntegral k x).deriv]; exact speed_pos k hk.1 hk.2 x
  have less : secondIntegral k (arcsin (s/k))<Floquet.E k :=
    mono (arcsin_lt_pi_div_two.mpr ((div_lt_one hk.1).mpr sk))
  have pos : 0<Floquet.E k := by
    change 0<secondIntegral k (π/2); rw [←full_E k hk.1 hk.2]; exact (full k hk.1 hk.2).E_pos
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) pos.le]

/-- Substitution of the manuscript's three endpoint jets into the
fixed-radius cubic gives a strictly negative coefficient. -/
theorem long_cusp_reduced_cubic (n : ℕ) {k s : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : 0<s) (sk : s<k) :
    let h := sqrt (k^2-s^2)
    let c := sqrt (1-s^2)
    let A := deriv (longRadius n s) (k^2)
    let Uuu := -2*s*c*k^2/h^3
    let Vuuu := -6*s*c^3*k^2/h^5
    let Vum := A+s*c/h^3
    let C := Vuuu-3*Vum*Uuu/A
    C=6*s*c*k^2/(h^5*A)*(secondIntegral k (arcsin (s/k))-2*((n:ℝ)+1)*Floquet.E k) ∧
      C<0 ∧ 0<Vum/A := by
  intro h c A Uuu Vuuu Vum C
  have gap := long_cusp_slope_gap n hk hs sk
  change s*c/h-(1-k^2)*A=_ ∧ s*c/h<(1-k^2)*A at gap
  have sm := (sq_lt_sq₀ hs.le hk.1.le).mpr sk
  have hp : 0<h := sqrt_pos.mpr (sub_pos.mpr sm)
  have cpos : 0<1-s^2 := by nlinarith [hk.1,hk.2]
  have cp : 0<c := sqrt_pos.mpr cpos
  have ap : 0<A := pos_of_mul_pos_right (lt_trans (div_pos (mul_pos hs cp) hp) gap.2)
    (by nlinarith [hk.1,hk.2] : 0≤1-k^2)
  have h2 : h^2=k^2-s^2 := sq_sqrt (sub_nonneg.mpr sm.le)
  have c2 : c^2=1-s^2 := sq_sqrt cpos.le
  have algebra : C=6*s*c*k^2/(h^5*A)*(s*c/h-(1-k^2)*A) := by
    dsimp only [C,Uuu,Vuuu,Vum]
    field_simp [hp.ne',ap.ne']
    linear_combination 6*k^2*h*A*(h2-c2)
  rw [algebra,←gap.1]
  have kp := hk.1
  exact ⟨rfl,mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr gap.2),
    div_pos (add_pos ap (div_pos (mul_pos hs cp) (pow_pos hp _))) ap⟩

end JacobiConcrete.Seam
