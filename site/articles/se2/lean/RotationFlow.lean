import SE2Conjugate.RotationChartDet
import Mathlib.Analysis.Calculus.Deriv.Inverse

noncomputable section
namespace SE2Inverse.PureOrientation
open Real Set Filter
open scoped Topology

def translation (p : Momentum) (h : ℝ) := p.1*cos h + p.2*sin h
/-- The extension is used only to define a globally invertible angle clock.
For small spatial momentum it agrees everywhere with the unit-energy speed. -/
def angularSpeed (p : Momentum) (h : ℝ) := sqrt (max (1/4) (1-(translation p h)^2))
def angleClock (p : Momentum) (h : ℝ) := ∫ z in (0:ℝ)..h, (angularSpeed p z)⁻¹

private theorem speed_pos (p : Momentum) (h : ℝ) : 0<angularSpeed p h :=
  sqrt_pos.mpr (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (le_max_left _ _))

private theorem density_cont : Continuous (fun z : Momentum × ℝ => (angularSpeed z.1 z.2)⁻¹) := by
  have H : Continuous (fun z : Momentum × ℝ => angularSpeed z.1 z.2) := by
    unfold angularSpeed translation; fun_prop
  exact H.inv₀ (fun z => (speed_pos z.1 z.2).ne')

theorem clock_derivative (p : Momentum) (h : ℝ) :
    HasDerivAt (angleClock p) (angularSpeed p h)⁻¹ h := by
  have C : Continuous (fun z => (angularSpeed p z)⁻¹) := density_cont.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
    (C.stronglyMeasurableAtFilter _ _) C.continuousAt

theorem clock_expands (p : Momentum) {a b : ℝ} (hab : a≤b) :
    b-a ≤ angleClock p b-angleClock p a := by
  have d : Differentiable ℝ (angleClock p) := fun x => (clock_derivative p x).differentiableAt
  have lower (x : ℝ) : 1 ≤ deriv (angleClock p) x := by
    rw [(clock_derivative p x).deriv,←one_div,le_div_iff₀ (speed_pos p x),one_mul]
    unfold angularSpeed
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,max_le (by norm_num) (by nlinarith [sq_nonneg (translation p x)])⟩
  simpa using mul_sub_le_image_sub_of_le_deriv d lower hab

private theorem clock_zero (p : Momentum) : angleClock p 0=0 := by simp [angleClock]

theorem clock_bijective (p : Momentum) : Function.Bijective (angleClock p) := by
  have mono : StrictMono (angleClock p) := fun a b hab => by linarith [clock_expands p hab.le]
  refine ⟨mono.injective,fun t => ?_⟩
  let a := min 0 t
  let b := max 0 t
  have ha : a≤0 := min_le_left _ _
  have hb : 0≤b := le_max_left _ _
  have l := clock_expands p ha
  have r := clock_expands p hb
  rw [clock_zero] at l r
  have C : Continuous (angleClock p) := continuous_iff_continuousAt.mpr fun x =>
    (clock_derivative p x).continuousAt
  exact intermediate_value_Icc (ha.trans hb) C.continuousOn
    (show t ∈ Icc (angleClock p a) (angleClock p b) from
      ⟨by linarith [show a≤t from min_le_right _ _],by linarith [show t≤b from le_max_right _ _]⟩) |>.elim
      fun x hx => ⟨x,hx.2⟩

def clockInverse (p : Momentum) (t : ℝ) : ℝ := (Equiv.ofBijective _ (clock_bijective p)).symm t

theorem clock_inverse (p : Momentum) (t : ℝ) : angleClock p (clockInverse p t)=t :=
  (Equiv.ofBijective _ (clock_bijective p)).apply_symm_apply t

theorem inverse_clock (p : Momentum) (h : ℝ) : clockInverse p (angleClock p h)=h :=
  (Equiv.ofBijective _ (clock_bijective p)).symm_apply_apply h

private theorem clock_dist (p : Momentum) (a b : ℝ) :
    dist a b ≤ dist (angleClock p a) (angleClock p b) := by
  simp only [Real.dist_eq]
  rcases le_total a b with h|h
  · have H := clock_expands p h
    rw [abs_of_nonpos (by linarith : a-b≤0), abs_of_nonpos (by linarith : angleClock p a-angleClock p b≤0)]
    linarith
  · have H := clock_expands p h
    rw [abs_of_nonneg (by linarith : 0≤a-b),abs_of_nonneg (by linarith : 0≤angleClock p a-angleClock p b)]
    exact H

theorem inverse_joint_continuous : Continuous (fun z : Momentum × ℝ => clockInverse z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let h := clockInverse z.1 z.2
  have C : Continuous (fun p : Momentum => angleClock p h) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' density_cont 0 h
  have B : Continuous (fun w : Momentum × ℝ => dist w.2 (angleClock w.1 h)) :=
    continuous_snd.dist (C.comp continuous_fst)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun w => ?_) (by simpa [h,clock_inverse] using B.continuousAt.tendsto (x := z))
  simpa only [clock_inverse] using clock_dist w.1 (clockInverse w.1 w.2) h

theorem inverse_rate (p : Momentum) (t : ℝ) :
    HasDerivAt (clockInverse p) (angularSpeed p (clockInverse p t)) t := by
  have emb : Continuous (fun t : ℝ => (p,t)) := continuous_const.prodMk continuous_id
  have cont : Continuous (clockInverse p) := by
    simpa only [Function.comp_def] using inverse_joint_continuous.comp emb
  simpa only [inv_inv] using (clock_derivative p (clockInverse p t)).of_local_left_inverse
    (g := clockInverse p) cont.continuousAt (inv_ne_zero (speed_pos _ _).ne') (.of_forall (clock_inverse p))

def flowHeading (σ : ℝ) (p : Momentum) (t : ℝ) := clockInverse p (σ*t)
def flowOmega (σ : ℝ) (p : Momentum) (t : ℝ) := σ*angularSpeed p (flowHeading σ p t)

theorem flow_heading_rate (σ : ℝ) (p : Momentum) (t : ℝ) :
    HasDerivAt (flowHeading σ p) (flowOmega σ p t) t := by
  change HasDerivAt (fun z => clockInverse p (σ*z)) (σ*angularSpeed p (clockInverse p (σ*t))) t
  simpa only [Function.comp_def,mul_one,mul_comm] using
    (inverse_rate p (σ*t)).comp t ((hasDerivAt_id' t).const_mul σ)

private theorem local_speed (p : Momentum) (hp : |p.1|+|p.2|<1/2) (h : ℝ) :
    angularSpeed p h=sqrt (1-(translation p h)^2) ∧ 0 < 1-(translation p h)^2 := by
  have U : |translation p h| < 1/2 := by
    refine lt_of_le_of_lt ((abs_add_le ..).trans (add_le_add ?_ ?_)) hp
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have ⟨hl,hr⟩ := abs_lt.mp U
  have sq := mul_pos (sub_pos.mpr hr) (show 0<1/2+translation p h by linarith)
  exact ⟨by unfold angularSpeed; rw [max_eq_right (by linarith : 1/4 ≤ 1-(translation p h)^2)],by nlinarith⟩

private theorem flow_initial (σ : ℝ) (p : Momentum) : flowHeading σ p 0=0 := by
  simpa [flowHeading,clock_zero] using inverse_clock p 0

private theorem unperturbed (σ t : ℝ) : flowHeading σ 0 t=σ*t := by
  have clock (h : ℝ) : angleClock 0 h=h := by
    norm_num [angleClock,angularSpeed,translation,sup_eq_right.mpr (by norm_num : (4:ℝ)⁻¹≤1)]
  simpa only [clock,flowHeading] using clock_inverse (0:Momentum) (σ*t)

/-- Conservation of unit energy holds for every time on either branch. -/
theorem flow_energy (σ : ℝ) (hs : σ^2=1) (p : Momentum) (hp : |p.1|+|p.2|<1/2) (t : ℝ) :
    (flowOmega σ p t)^2+(translation p (flowHeading σ p t))^2=1 := by
  unfold flowOmega
  rw [mul_pow,hs,one_mul,(local_speed p hp _).1,Real.sq_sqrt (local_speed p hp _).2.le]
  ring

/-- The constructed angular momentum satisfies the second Hamilton equation,
with the two spatial momenta constant. -/
theorem flow_angular_acceleration (σ : ℝ) (hs : σ^2=1) (p : Momentum)
    (hp : |p.1|+|p.2|<1/2) (t : ℝ) :
    let h := flowHeading σ p t
    HasDerivAt (flowOmega σ p) (translation p h*(p.1*sin h-p.2*cos h)) t := by
  intro h
  have H := flow_heading_rate σ p t
  have U := (H.cos.const_mul p.1).add (H.sin.const_mul p.2)
  have R := (((U.pow 2).const_sub 1).sqrt (local_speed p hp h).2.ne').const_mul σ
  have fn : flowOmega σ p = fun z => σ*sqrt (1-(translation p (flowHeading σ p z))^2) := by
    funext z; unfold flowOmega; rw [(local_speed p hp _).1]
  rw [fn]
  apply R.congr_deriv
  let u := translation p h
  let v := sqrt (1-u^2)
  have vn : v≠0 := (Real.sqrt_pos.mpr (local_speed p hp h).2).ne'
  have O : flowOmega σ p t=σ*v := by unfold flowOmega; rw [(local_speed p hp _).1]
  change σ*(-((2:ℝ)*u^(2-1)*(p.1*(-sin h*flowOmega σ p t)+p.2*(cos h*flowOmega σ p t)))/(2*v))=u*(p.1*sin h-p.2*cos h)
  rw [O,←mul_div_assoc,div_eq_iff (mul_ne_zero (by norm_num) vn)]
  rcases sq_eq_one_iff.mp hs with eq|eq <;> rw [eq] <;> ring

/-- The two integrated spatial coordinates solve the canonical velocity
equations and start at the origin. -/
theorem flow_spatial_rate (σ : ℝ) (p : Momentum) (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    let h := flowHeading σ p t
    spatialProjection (flowHeading σ) g 0 p=0 ∧
    HasDerivAt (fun z => spatialProjection (flowHeading σ) g z p) (translation p h*g h) t := by
  intro h
  have C : Continuous (flowHeading σ p) := continuous_iff_continuousAt.mpr fun z =>
    (flow_heading_rate σ p z).continuousAt
  have V : Continuous (fun z => translation p (flowHeading σ p z)*g (flowHeading σ p z)) := by
    unfold translation
    exact ((continuous_const.mul (continuous_cos.comp C)).add (continuous_const.mul (continuous_sin.comp C))).mul (hg.comp C)
  exact ⟨by simp [spatialProjection],intervalIntegral.integral_hasDerivAt_right
    (V.intervalIntegrable _ _) (V.stronglyMeasurableAtFilter _ _) V.continuousAt⟩

/-- For small momentum, any unit-energy solution with the same initial
heading and sign is recovered uniquely by the elapsed-time integral. -/
theorem flow_heading_unique (σ : ℝ) (hs : σ^2=1) (p : Momentum) (hp : |p.1|+|p.2|<1/2)
    (θ ω : ℝ → ℝ) (T : ℝ) (initial : θ 0=0) (sign : 0<σ*ω 0)
    (cont : ContinuousOn ω (Icc 0 T))
    (rate : ∀ t ∈ Icc 0 T, HasDerivAt θ (ω t) t)
    (energy : ∀ t ∈ Icc 0 T, (ω t)^2+(translation p (θ t))^2=1) :
    ∀ t ∈ Icc 0 T, θ t=flowHeading σ p t := by
  have branch := rotation_speed_sign p.1 p.2 σ T (by linarith) θ ω cont sign energy
  have H (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun z => angleClock p (θ z)-σ*z) 0 t := by
    have eqw : ω t=σ*angularSpeed p (θ t) := by
      have u := energy t ht
      rw [(local_speed p hp _).1]
      have S := Real.sq_sqrt (local_speed p hp (θ t)).2.le
      have pos := Real.sqrt_nonneg (1-(translation p (θ t))^2)
      have B := branch t ht
      rcases sq_eq_one_iff.mp hs with eq|eq <;> subst σ <;> simp at B ⊢ <;> nlinarith
    have A := ((clock_derivative p (θ t)).comp t (rate t ht)).sub ((hasDerivAt_id' t).const_mul σ)
    apply A.congr_deriv
    rw [eqw]
    field_simp [(speed_pos p (θ t)).ne']
    ring
  have same := constant_of_has_deriv_right_zero
    (fun z hz => (H z hz).continuousAt.continuousWithinAt)
    (fun z hz => (H z (mem_Icc_of_Ico hz)).hasDerivWithinAt)
  intro t ht
  have eq := same t ht
  have clear : angleClock p (θ t)=σ*t := by
    change angleClock p (θ t)-σ*t=angleClock p (θ 0)-σ*0 at eq
    simpa [initial,clock_zero,sub_eq_zero] using eq
  rw [← inverse_clock p (θ t),clear]; rfl

/-- Uniqueness also holds for each Cartesian component, obtained by taking
g = cos or g = sin. The comparison path uses the same canonical momenta. -/
theorem flow_spatial_unique (σ : ℝ) (hs : σ^2=1) (p : Momentum) (hp : |p.1|+|p.2|<1/2)
    (θ ω x g : ℝ → ℝ) (hg : Continuous g) (T : ℝ) (initial : θ 0=0) (sign : 0<σ*ω 0)
    (cont : ContinuousOn ω (Icc 0 T))
    (rate : ∀ t ∈ Icc 0 T, HasDerivAt θ (ω t) t)
    (energy : ∀ t ∈ Icc 0 T, (ω t)^2+(translation p (θ t))^2=1)
    (origin : x 0=0)
    (velocity : ∀ t ∈ Icc 0 T, HasDerivAt x (translation p (θ t)*g (θ t)) t) :
    ∀ t ∈ Icc 0 T, x t=spatialProjection (flowHeading σ) g t p := by
  have heading := flow_heading_unique σ hs p hp θ ω T initial sign cont rate energy
  apply eq_of_has_deriv_right_eq (f' := fun t => translation p (θ t)*g (θ t))
  · exact fun t ht => (velocity t (mem_Icc_of_Ico ht)).hasDerivWithinAt
  · intro t ht
    rw [heading t (mem_Icc_of_Ico ht)]
    exact (flow_spatial_rate σ p g hg t).2.hasDerivWithinAt
  · exact fun t ht => (velocity t ht).continuousAt.continuousWithinAt
  · exact fun t _ => (flow_spatial_rate σ p g hg t).2.continuousAt.continuousWithinAt
  · exact origin.trans (flow_spatial_rate σ p g hg 0).1.symm

/-- The locally physical endpoint has this signed determinant at every pure
rotation and positive flight time. All inputs for the trajectory family
are supplied by the inverse elapsed-time construction. -/
theorem pure_rotation_endpoint_det (γ T : ℝ) (hγ : sin (γ/2)=0) (ht : 0<T) :
    let σ := -cos (γ/2)
    let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
      fderiv ℝ (rotationChartEndpoint (flowHeading σ)) ![γ,0,T] (Pi.single j 1) i
    A.det=(T^2-sin T^2)/16 ∧ 0<A.det := by
  intro σ A
  have hs : σ^2=1 := by simpa [σ,hγ] using sin_sq_add_cos_sq (γ/2)
  have hc : Continuous (flowHeading σ).uncurry :=
    inverse_joint_continuous.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  apply hamiltonian_family_chart_det (flowHeading σ) (flowOmega σ) hc γ T hγ ht (unperturbed σ)
  let z : ChartPoint := ![γ,0,T]
  let p := fun q : ChartPoint => pendulumMomentum (q 0) (q 1)
  have P : p z=0 := by simp [z,p,pendulumMomentum,hγ]
  have sp : ∀ᶠ q in 𝓝 z, |(p q).1|+|(p q).2|<1/2 := by
    have H : Continuous (fun q => |(p q).1|+|(p q).2|) := by dsimp [p,pendulumMomentum]; fun_prop
    exact H.continuousAt (Iio_mem_nhds (by simp [P]))
  have sg : ∀ᶠ q : ChartPoint in 𝓝 z, 0 < σ*(-cos (q 0/2)) := by
    have H : Continuous (fun q : ChartPoint => σ*(-cos (q 0/2))) := by fun_prop
    apply H.continuousAt
    apply Ioi_mem_nhds
    change 0<σ*σ
    nlinarith
  filter_upwards [sp,sg] with q small sign
  have E := flow_energy σ hs (p q) small 0
  have init := flow_initial σ (p q)
  have initω : flowOmega σ (p q) 0= -cos (q 0/2) := by
    rw [init] at E
    have es : (flowOmega σ (p q) 0)^2=(cos (q 0/2))^2 := by
      simp only [translation,cos_zero,sin_zero,mul_one,mul_zero,add_zero] at E
      change (flowOmega σ (p q) 0)^2+sin (q 0/2)^2=1 at E
      linarith [sin_sq_add_cos_sq (q 0/2)]
    have pos := speed_pos (p q) (flowHeading σ (p q) 0)
    rcases sq_eq_one_iff.mp hs with eq|eq <;> rw [eq] at sign pos <;>
      simp only [flowOmega,eq,one_mul,neg_one_mul] at es ⊢ <;> nlinarith
  refine ⟨init,initω,?_,fun t _ => ⟨flow_heading_rate σ (p q) t,flow_energy σ hs (p q) small t⟩⟩
  have ct : Continuous (flowHeading σ (p q)) := continuous_iff_continuousAt.mpr fun t =>
    (flow_heading_rate σ (p q) t).continuousAt
  unfold flowOmega angularSpeed translation
  fun_prop

end SE2Inverse.PureOrientation
