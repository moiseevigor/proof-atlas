import SE2Conjugate.SeamCuspWindow
import SE2Conjugate.MaxwellCanonical

noncomputable section
namespace JacobiConcrete
open Set Real Filter

/-- The travel time of a period-n Maxwell source in amplitude variables. -/
def cuspClock (n : ℕ) (k : ℝ) := 2*k*firstIntegral k (maxwellAmplitude n k)

theorem cusp_clock_continuous (n : ℕ) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (cuspClock n) k := by
  have amp := (maxwell_amplitude_derivative n hk).continuousAt
  have pair : ContinuousAt (fun x : ℝ => (x,maxwellAmplitude n x)) k := continuousAt_id.prodMk amp
  have t : ContinuousAt (fun x : ℝ => firstIntegral x (maxwellAmplitude n x)) k := (firstIntegral_joint_continuousAt k (maxwellAmplitude n k) hk.1 hk.2).comp (f := fun x : ℝ => (x,maxwellAmplitude n x)) pair
  exact (continuousAt_const.mul continuousAt_id).mul t

theorem cusp_clock_eq (n : ℕ) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    cuspClock n k = 2*k*(full k hk.1 hk.2).toJacobiPeriodic.pM n := by
  simp only [cuspClock,maxwellAmplitude,dif_pos hk,integral_amplitude]

/-- Every continuous observation of the modulus of an off-seam source
concentrates at its cusp value, uniformly over both midpoint phases. -/
theorem cusp_observable_limit {E : Type*} [TopologicalSpace E] (n : ℕ)
    {α : ℝ} (ha : α∈Ioo 0 (π/2)) {f : ℝ → E}
    (hf : ContinuousAt f (maxwellTransition n α)) {U : Set E}
    (hU : U ∈ nhds (f (maxwellTransition n α))) :
    ∀ᶠ R in nhds (maxwellTransitionRadius n α), 0<R →
      ∀ z ∈ maxwellRaySources n α R, f z.1 ∈ U := by
  let κ := maxwellTransition n α
  obtain ⟨hκ,_⟩ := maxwell_transition_spec n ha
  have pre : f ⁻¹' U ∈ nhds κ := hf hU
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp pre
  obtain ⟨r,above,top⟩ := exists_between (lt_min hκ.2 (show κ < κ+ε by linarith))
  have cap := maxwell_radius_strictMono n α hκ ⟨hκ.1.trans above,lt_of_lt_of_le top (min_le_left _ _)⟩ above
  filter_upwards [Iio_mem_nhds cap] with R low
  intro hr z hz
  obtain ⟨lo,hi⟩ := cusp_off_modulus_window n ha hr ⟨above,lt_of_lt_of_le top (min_le_left _ _)⟩ low z hz
  apply ball
  rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr lo)]
  have bound := lt_of_lt_of_le top (min_le_right _ _)
  linarith

/-- In canonical physical source coordinates, modulus and travel time approach
their cusp values together, for every off-seam source in the period. -/
theorem cusp_modulus_time_limit (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    let κ := maxwellTransition n α
    ∀ U ∈ nhds (κ,cuspClock n κ), ∀ᶠ R in nhds (maxwellTransitionRadius n α),
      0<R → ∀ z ∈ offRayCell n α R, (z.1,z.2.2) ∈ U := by
  intro κ U hU
  obtain ⟨hk,_⟩ := maxwell_transition_spec n ha
  have obs : ContinuousAt (fun k : ℝ => (k,cuspClock n k)) κ :=
    continuousAt_id.prodMk (cusp_clock_continuous n hk)
  filter_upwards [cusp_observable_limit n ha obs hU] with R bound
  rintro pos _ ⟨⟨k,τ⟩,mem,rfl⟩
  have domain := mem.choose
  have b := bound pos (k,τ) mem
  change (k,cuspClock n k) ∈ U at b
  rw [cusp_clock_eq n domain] at b
  simpa only [maxwellInitial,dif_pos domain,Prod.fst,Prod.snd,full] using b

/-- The limiting Maxwell time is exactly the travel time of the long seam
source, in the same actual period. -/
theorem cusp_clock_at_long_source (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    let k := maxwellTransition n α
    let hk := (maxwell_transition_spec n ha).1
    cuspClock n k = (core k hk.1 hk.2).seamTime (Seam.quarterPhase (sin α) k) n := by
  intro k hk
  have threshold : maxwellWeight n k=sin α^2 := (maxwell_transition_spec n ha).2
  let J := core k hk.1 hk.2
  let F := J.toJacobiFull
  let p := F.toJacobiPeriodic.pM n
  let s := sin α
  let u := Seam.quarterPhase s k
  let v := (2*(n:ℝ)+2)*J.K-p
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sk := (sq_lt_sq₀ sp.le hk.1.le).mp (maxwell_threshold_radius n ha hk threshold).1
  obtain ⟨quart,ks,_⟩ := Seam.quarter_spec hk sp sk.le
  change u∈Ioc 0 J.K at quart
  change k*J.s u=s at ks
  have band := (F.toJacobiPeriodic.pM_spec n).1
  change (2*(n:ℝ)+1)*J.K<p ∧ p<(2*(n:ℝ)+2)*J.K at band
  have vin : v∈Icc 0 J.K := by dsimp [v]; constructor <;> linarith [band.1,band.2]
  have sv : J.s p^2=J.s v^2 := by
    conv_lhs => rw [show p=(2*J.K-v)+2*(n:ℝ)*J.K by dsimp [v]; ring,J.s_shift_n,J.s_reflect]
    rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have w : k^2*J.s p^2=s^2 := by
    rw [maxwellWeight,maxwellAmplitude,dif_pos hk] at threshold; exact threshold
  have uq : v=u := by
    apply J.s2_strictMonoOn.injOn vin ⟨quart.1.le,quart.2⟩
    change J.s v^2=J.s u^2
    rw [← sv]; apply mul_left_cancel₀ (pow_ne_zero 2 hk.1.ne')
    rw [w,← mul_pow,ks]
  have clock : J.seamTime u n=2*k*p := by
    change k*(4*J.K-2*u)+(n:ℝ)*(4*(k*J.K))=_
    rw [← uq]; dsimp [v]; ring
  exact (cusp_clock_eq n hk).trans clock.symm

end JacobiConcrete
