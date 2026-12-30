import SE2Conjugate.SeamCuspPhysical
import Mathlib.Analysis.Calculus.Deriv.Inverse

noncomputable section
namespace JacobiConcrete.Seam
open Real Set Filter
open scoped Topology

/-- Squared modulus selected by the longitudinal coordinate on the long seam.
The geometric inverse is restricted to radii above the join. -/
def longSeamModulus (n : ℕ) (s : ℝ) :=
  Function.invFunOn (longRadius n s) (Ioo (s^2) 1)

/-- The seam modulus has the reciprocal longitudinal derivative. -/
theorem long_seam_inverse_derivative (n : ℕ) {s k : ℝ} (hs : 0<s)
    (sk : s<k) (hk : k∈Ioo (0:ℝ) 1) :
    let m := k^2
    let R := longRadius n s m
    longSeamModulus n s R=m ∧
      HasDerivAt (longSeamModulus n s) (deriv (longRadius n s) m)⁻¹ R := by
  intro m R
  let f := longRadius n s
  let g := longSeamModulus n s
  let D := Ioo (s^2) (1:ℝ)
  let T := Ioi (joinRadius n s)
  have bij : BijOn f D T := long_range hs (sk.trans hk.2) n
  have hm : m∈D := ⟨(sq_lt_sq₀ hs.le hk.1.le).mpr sk,by dsimp [m]; nlinarith [hk.1,hk.2]⟩
  have hr := bij.mapsTo hm
  have map : MapsTo g T D := bij.surjOn.mapsTo_invFunOn
  have left : LeftInvOn g f D := bij.injOn.leftInvOn_invFunOn
  have right : RightInvOn g f T := bij.surjOn.rightInvOn_invFunOn
  have mono : StrictMonoOn f D := by
    intro a ha b hb hab
    have root {x : ℝ} (hx : x∈D) : √x∈Ioo s 1 :=
      ⟨by nlinarith [sq_sqrt ((sq_nonneg s).trans hx.1.le),hx.1,sqrt_nonneg x],
       by simpa using sqrt_lt_sqrt ((sq_nonneg s).trans hx.1.le) hx.2⟩
    have h := long_increasing hs n (root ha) (root hb) (sqrt_lt_sqrt ((sq_nonneg s).trans ha.1.le) hab)
    simpa only [f,longRadius,cellDrift,sq_sqrt ((sq_nonneg s).trans ha.1.le),
      sq_sqrt ((sq_nonneg s).trans hb.1.le)] using h
  have inc : StrictMonoOn g T := by
    intro a ha b hb hab
    apply (mono.lt_iff_lt (map ha) (map hb)).mp
    rwa [right ha,right hb]
  have rev : g R=m := left hm
  have nb : T∈𝓝 R := Ioi_mem_nhds hr
  have cont : ContinuousAt g R := by
    apply inc.continuousAt_of_image_mem_nhds nb
    apply Filter.mem_of_superset (Ioo_mem_nhds (map hr).1 (map hr).2)
    intro x hx
    exact ⟨f x,bij.mapsTo hx,left hx⟩
  have h := ((drift_derivative ⟨(sq_nonneg s).trans_lt hm.1,hm.2⟩).const_mul ((n:ℝ)+1)).sub
    ((short_modulus_derivative hs (sk.trans hk.2) hm.1).const_mul 2)
  have dif : DifferentiableAt ℝ f m := h.differentiableAt
  have gap := (long_cusp_slope_gap n hk hs sk).2
  have pos : 0<deriv f m := pos_of_mul_pos_right
    (lt_trans (div_pos (mul_pos hs (sqrt_pos.mpr (by nlinarith [sk.trans hk.2] : 0<1-s^2)))
      (sqrt_pos.mpr (sub_pos.mpr hm.1))) gap) (sub_nonneg.mpr hm.2.le)
  have atInv : HasDerivAt f (deriv f m) (g R) := by rw [rev]; exact dif.hasDerivAt
  refine ⟨rev,HasDerivAt.of_local_left_inverse cont atInv pos.ne' ?_⟩
  filter_upwards [nb] with x hx using right hx

/-- Along the seam the transverse angular slope, expressed in the physical
longitudinal coordinate, has strictly positive derivative at the transition. -/
theorem long_seam_radius_unfolding (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    let m := (maxwellTransition n α)^2
    let R := longRadius n (sin α) m
    let H := fun r => deriv (longChartV n α (longSeamModulus n (sin α) r)) 0
    HasDerivAt H (deriv (fun M => deriv (longChartV n α M) 0) m /
      deriv (longRadius n (sin α)) m) R ∧ 0<deriv H R := by
  intro m R H
  have hk := (maxwell_transition_spec n ha).1
  have dom := (maxwell_long_equation n ha).1
  have hs := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  obtain ⟨rev,inv⟩ := long_seam_inverse_derivative n hs ((sq_lt_sq₀ hs.le hk.1.le).mp dom.1) hk
  have d := (long_chart_mixed_derivative n ha dom).differentiableAt.hasDerivAt
  have atInv : HasDerivAt (fun M => deriv (longChartV n α M) 0)
      (deriv (fun M => deriv (longChartV n α M) 0) m) (longSeamModulus n (sin α) R) := by
    change longSeamModulus n (sin α) R=m at rev
    rw [rev]; exact d
  have h := atInv.comp R inv
  refine ⟨?_,?_⟩
  · rw [div_eq_mul_inv]; exact h
  · rw [show deriv H R=_ from h.deriv,←div_eq_mul_inv]
    exact (long_transition_chart_criterion n ha).2

end JacobiConcrete.Seam
