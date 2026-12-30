import SE2Conjugate.SeamCuspClock

noncomputable section
namespace JacobiConcrete
open Set Real Filter

/-- The signed Jacobi cosine selected by the prescribed heading. -/
def cuspPhaseCos (n : ℕ) (α k : ℝ) :=
  -(speed k (maxwellAmplitude n k)*tan α)/(k*sin (maxwellAmplitude n k))

theorem cusp_phase_cosine_eq (n : ℕ) {α k τ : ℝ} (ha : α∈Ioo 0 (π/2))
    (hk : k∈Ioo (0:ℝ) 1) (heading : τ∈maxwellHeadingPhases n hk α)
    (hs : sin (maxwellAmplitude n k) ≠ 0) :
    (core k hk.1 hk.2).c τ = cuspPhaseCos n α k := by
  let J := core k hk.1 hk.2
  let p := J.toJacobiFull.toJacobiPeriodic.pM n
  have eqs : sin (maxwellAmplitude n k)=J.s p := by simp only [maxwellAmplitude,dif_pos hk]; rfl
  have eqd : speed k (maxwellAmplitude n k)=J.d p := by simp only [maxwellAmplitude,dif_pos hk]; rfl
  rw [cuspPhaseCos,eqs,eqd]
  exact (J.heading_cosine_iff τ p α ⟨by linarith [ha.1,pi_pos],ha.2⟩ (eqs ▸ hs)).mp heading.2

theorem cusp_phase_cosine_threshold (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    let κ := maxwellTransition n α
    (cuspPhaseCos n α κ)^2=1 ∧ ContinuousAt (cuspPhaseCos n α) κ := by
  intro κ
  obtain ⟨hk,w⟩ := maxwell_transition_spec n ha
  change κ ∈ Ioo (0:ℝ) 1 at hk
  let A := maxwellAmplitude n κ
  change κ^2*sin A^2=sin α^2 at w
  have sa := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have ca := cos_pos_of_mem_Ioo (show α∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  have hs : sin A ≠ 0 := by intro h; rw [h] at w; nlinarith
  constructor
  · change (-(speed κ A*tan α)/(κ*sin A))^2=1
    rw [tan_eq_sin_div_cos]
    field_simp [hk.1.ne',hs,ca.ne']
    rw [speed_sq κ A hk.1 hk.2]
    nlinarith [sin_sq_add_cos_sq α,congrArg (· * cos α^2) w,congrArg (· * sin α^2) w,
      congrArg (· * sin α^2) (sin_sq_add_cos_sq α)]
  · have amp := (maxwell_amplitude_derivative n hk).continuousAt
    have pair : ContinuousAt (fun x : ℝ => (x,maxwellAmplitude n x)) κ := continuousAt_id.prodMk amp
    have d := speed_joint_continuous.continuousAt.comp (f:=fun x : ℝ => (x,maxwellAmplitude n x)) pair
    exact (d.mul continuousAt_const).neg.div (continuousAt_id.mul (continuous_sin.continuousAt.comp amp)) (mul_ne_zero hk.1.ne' hs)

/-- Both midpoint phases converge on the amplitude circle to the same signed
point. The squared distance to that point equals a continuous modulus observation. -/
theorem cusp_midpoint_circle_limit (n : ℕ) {α ε : ℝ} (ha : α∈Ioo 0 (π/2)) (he : 0<ε) :
    let C := cuspPhaseCos n α (maxwellTransition n α)
    ∀ᶠ R in nhds (maxwellTransitionRadius n α), 0<R →
      ∀ k τ : ℝ, ∀ h : (k,τ)∈maxwellRaySources n α R,
        let J := core k h.choose.1 h.choose.2
        (J.c τ-C)^2+(J.s τ)^2 < ε^2 := by
  intro C
  obtain ⟨sq,cont⟩ := cusp_phase_cosine_threshold n ha
  let f := fun k => 2-2*C*cuspPhaseCos n α k
  have cf : ContinuousAt f (maxwellTransition n α) := continuousAt_const.sub (continuousAt_const.mul cont)
  have zero : f (maxwellTransition n α)=0 := by change 2-2*C*C=0; change C^2=1 at sq; nlinarith
  have inside : Iio (ε^2)∈nhds (f (maxwellTransition n α)) := Iio_mem_nhds (zero ▸ sq_pos_of_pos he)
  filter_upwards [cusp_observable_limit n ha cf inside] with R obs
  intro hr k τ h
  let hk := h.choose
  let J := core k hk.1 hk.2
  obtain ⟨heading,weight,_⟩ := (maxwell_source_iff n ha hr hk).mp h
  have hs : sin (maxwellAmplitude n k)≠0 := by
    intro z; rw [maxwellWeight,z] at weight; nlinarith [sq_nonneg (sin α)]
  have eq := cusp_phase_cosine_eq n ha hk heading hs
  have bound := obs hr (k,τ) h
  change 2-2*C*cuspPhaseCos n α k < ε^2 at bound
  change J.c τ=cuspPhaseCos n α k at eq
  rw [← eq] at bound
  change C^2=1 at sq
  change (J.c τ-C)^2+(J.s τ)^2 < ε^2
  nlinarith [J.sc τ]

end JacobiConcrete
