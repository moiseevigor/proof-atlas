import SE2Conjugate.RayCuspHeadingLimit

noncomputable section
namespace JacobiConcrete
open Real Set Filter Topology

/-- Eliminate the terminal amplitude: the physical radius and the half-heading
determine sin(α)/k directly and without subtracting nearly equal numbers. -/
theorem ray_cusp_heading_identity (n : ℕ) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) (π/2)) :
    let k := maxwellTransition n a
    let R := maxwellTransitionRadius n a
    sin a * √(R^2+4*cos a^2) = k*R := by
  intro k R
  obtain ⟨hk,weight⟩ := maxwell_transition_spec n ha
  obtain ⟨gap,rad⟩ := maxwell_threshold_radius n ha hk weight
  change R = 2*sin a*cos a/√(k^2-sin a^2) at rad
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp := cos_pos_of_mem_Ioo ⟨by linarith [ha.1,pi_pos],ha.2⟩
  have dp := sqrt_pos.2 (sub_pos.mpr gap)
  have rp : 0 < R := rad ▸ div_pos (by positivity) dp
  have eq := congrArg (fun x : ℝ => x^2) ((eq_div_iff dp.ne').mp rad)
  simp only [mul_pow,sq_sqrt (sub_nonneg.mpr gap.le)] at eq
  apply (sq_eq_sq₀ (by positivity) (mul_nonneg hk.1.le rp.le)).mp
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]; linarith only [eq]

/-- At fixed period the full heading divided by the cubed transition
modulus tends to (n+1)π. -/
theorem ray_cusp_normalized_heading_limit (n : ℕ) :
    Tendsto (fun a => (2*a)/(maxwellTransition n a)^3) (𝓝[>] 0) (𝓝 (((n+1:ℕ):ℝ)*π)) := by
  let k := maxwellTransition n
  let R := maxwellTransitionRadius n
  let b := ((n+1:ℕ):ℝ)*π
  have N := ray_cusp_normalized_radius_limit n
  change Tendsto (fun a => R a/(k a)^2) _ (𝓝 b) at N
  have K := ray_cusp_transition_limit n
  have domain := Ioo_mem_nhdsGT (show (0:ℝ) < π/2 by positivity)
  have rr : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have H := N.mul (K.pow 2)
    apply (show Tendsto (fun a => R a/(k a)^2*(k a)^2) _ (𝓝 0) by simpa [k] using H).congr'
    filter_upwards [domain] with a ha using div_mul_cancel₀ _ (pow_ne_zero _ (maxwell_transition_spec n ha).1.1.ne')
  have C : Tendsto cos (𝓝[>] (0:ℝ)) (𝓝 1) := by simpa using continuous_cos.continuousAt.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  have D := ((rr.pow 2).add ((C.pow 2).const_mul 4)).sqrt
  have dlim : Tendsto (fun a => √((R a)^2+4*cos a^2)) (𝓝[>] 0) (𝓝 2) := by
    convert D using 1; norm_num
    exact (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num) |>.symm
  have S : Tendsto (fun a : ℝ => sin a/a) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul,smul_eq_mul] using (hasDerivAt_sin 0).tendsto_slope_zero_right
  have H := (N.const_mul 2).div (S.mul dlim) (by norm_num)
  apply (show Tendsto (fun a => (2*(R a/(k a)^2))/((sin a/a)*√((R a)^2+4*cos a^2))) _ (𝓝 b) by
    simpa [Pi.div_def,show 2*b/(1*2)=b by ring] using H).congr'
  filter_upwards [domain] with a ha
  have id := ray_cusp_heading_identity n ha
  change sin a*√((R a)^2+4*cos a^2)=k a*R a at id
  have kp := (maxwell_transition_spec n ha).1.1
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp := cos_pos_of_mem_Ioo ⟨by linarith [ha.1,pi_pos],ha.2⟩
  have ds : 0 < √((R a)^2+4*cos a^2) := by positivity
  change 0 < k a at kp
  change (2*(R a/(k a)^2))/((sin a/a)*√((R a)^2+4*cos a^2)) = (2*a)/(k a)^3
  have rp : R a ≠ 0 := by intro h; exact (mul_pos sp ds).ne' (id.trans (by rw [h,mul_zero]))
  rw [show (sin a/a)*√((R a)^2+4*cos a^2)=k a*R a/a by rw [←id]; ring]
  field_simp [kp.ne',rp,ha.1.ne']

end JacobiConcrete
