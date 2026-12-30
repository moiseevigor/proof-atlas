import SE2Conjugate.HamiltonianFlow

/-! First variation in the rotating amplitude chart. The spatial covector
has coordinates (0,-σ/k) in the frame rotated by the initial angle. -/
noncomputable section
namespace JacobiConcrete.AmplitudeChart

def terminalCovector (σ : ℝ) (z : V3) : V3 →L[ℝ] ℝ :=
  (-σ / z 2) • ((-Real.sin (angle 0 z)) • coord 0 + Real.cos (angle 0 z) • coord 1)
    - Real.cos (z 1) • coord 2

/-- Components on the forward, angular and signed transverse directions.
These are the rotating Hamiltonian momenta at the terminal amplitude. -/
theorem terminal_momenta (σ : ℝ) (z : V3) (h0 : 0 < z 2) (h1 : z 2 < 1) :
    let θ := angle 0 z - angle 1 z
    let cov := terminalCovector σ z
    cov ![Real.cos θ, Real.sin θ, 0] = σ * Real.sin (z 1) ∧
    cov ![0,0,1] = -Real.cos (z 1) ∧
    cov ![Real.sin θ, -Real.cos θ, 0] = σ * speed (z 2) (z 1) / z 2 := by
  let A := angle 0 z
  let θ := A - angle 1 z
  have ha : A - θ = angle 1 z := by dsimp [θ]; ring
  have sn := Real.sin_sub A θ
  have cs := Real.cos_sub A θ
  rw [ha, angle_sin 1 z h0 h1] at sn
  rw [ha, angle_cos] at cs
  change _ ∧ _ ∧ _
  refine ⟨?_, by simp [terminalCovector,coord], ?_⟩
  · change (-σ / z 2) * (-Real.sin A * Real.cos θ + Real.cos A * Real.sin θ) - Real.cos (z 1) * 0 = _
    simp only [mul_zero, sub_zero]
    field_simp [h0.ne']
    linear_combination -σ * sn
  · change (-σ / z 2) * (-Real.sin A * Real.sin θ + Real.cos A * -Real.cos θ) - Real.cos (z 1) * 0 = _
    simp only [mul_zero, sub_zero]
    field_simp [h0.ne']
    linear_combination -σ * cs

private theorem primitive_variation (i : Fin 3) (z v : V3) (h0 : 0 < z 2) (h1 : z 2 < 1) :
    (dFirst i z v - dSecond i z v) / z 2 + Real.cos (z i) * dAngle i z v =
      z 2 * dFirst i z v + first i z * v 2 := by
  have hd := (speed_pos (z 2) h0 h1 (z i)).ne'
  have hk : 1 - (z 2)^2 ≠ 0 := by nlinarith
  simp [dFirst, dSecond, dAngle, coord, first, weight, firstModulusPrimitive,
    secondModulusPrimitive, boundaryTerm]
  field_simp [hd, hk, h0.ne']
  ring_nf
  rw [speed_sq _ _ h0 h1, show Real.cos (z i)^2 = 1 - Real.sin (z i)^2 by
    linarith [Real.cos_sq_add_sin_sq (z i)]]
  ring

theorem amplitude_first_variation (σ : ℝ) (hs : σ^2=1) (z v : V3)
    (h0 : 0 < z 2) (h1 : z 2 < 1) :
    terminalCovector σ z (dEndpoint σ z v) = dSource z v 0 := by
  have ha := primitive_variation 0 z v h0 h1
  have hb := primitive_variation 1 z v h0 h1
  have hy := rotated_y z v
  simp [terminalCovector, dEndpoint, coord, dSource]
  unfold q at hy
  unfold dW at hy
  simp only [sub_apply, add_apply] at hy
  field_simp [h0.ne'] at ha hb ⊢
  linear_combination (norm := ring_nf) hb - ha - σ^2 * hy
  rw [hs]
  ring

theorem rectified_first_variation (σ : ℝ) (hs : σ^2 = 1) (y v : V3)
    (h0 : 0 < y 2) (h1 : y 2 < 1) :
    terminalCovector σ (inverseSource y) (fderiv ℝ (rectifiedEndpoint σ) y v) = v 0 := by
  have hm := inverse_source_modulus y h0 h1
  rw [(rectified_deriv σ y h0 h1).fderiv, ContinuousLinearMap.comp_apply,
    amplitude_first_variation σ hs _ _ (by rwa [hm]) (by rwa [hm]),
    inverse_linear_right _ _ (by rwa [hm]) (by rwa [hm])]

/-- Manuscript coordinates in the order (time, initial phase, modulus). -/
def paperSource (y : V3) : V3 := ![y 0, y 2 * y 1, y 2]

def paperEndpoint (σ : ℝ) := rectifiedEndpoint σ ∘ paperSource

theorem paperEndpoint_eq (σ : ℝ) (y : V3) (h0 : 0 < y 2) (h1 : y 2 < 1) :
    let J := full (y 2) h0 h1
    paperEndpoint σ y =
      ![J.endpointX σ (y 1) (y 0), J.endpointY σ (y 1) (y 0), J.endpointTheta (y 1) (y 0)] := by
  simpa [paperEndpoint, paperSource, h0.ne'] using
    rectified_eq_concrete σ (paperSource y) h0 h1

/-- The covector in the first variation has the momenta of the actual
Hamiltonian solution, in the same forward/angular/transverse order. -/
theorem rotating_terminal_momenta (σ : ℝ) (y : V3) (h0 : 0 < y 2) (h1 : y 2 < 1) :
    let q := rotatingState (y 2) h0 h1 σ (y 1) (y 0)
    let cov := terminalCovector σ (inverseSource (paperSource y))
    cov ![Real.cos (q 2), Real.sin (q 2),0] = q 3 ∧ cov ![0,0,1] = q 4 ∧
    cov ![Real.sin (q 2), -Real.cos (q 2),0] = q 5 := by
  let z := inverseSource (paperSource y)
  have hk : z 2 = y 2 := inverse_source_modulus (paperSource y) h0 h1
  have hb : z 1 = amplitude (y 2) h0 h1 (y 1 + y 0 / y 2) := by
    have hu : (y 2 * y 1 + y 0) / y 2 = y 1 + y 0 / y 2 := by field_simp
    simp [z, inverseSource, paperSource, h0, h1, hu]
  have hθ : angle 0 z - angle 1 z = (full (y 2) h0 h1).endpointTheta (y 1) (y 0) :=
    congrFun (paperEndpoint_eq σ y h0 h1) 2
  have h := terminal_momenta σ z (by rwa [hk]) (by rwa [hk])
  dsimp only at h
  rw [hθ,hb,hk] at h
  exact h

def paperSourceDiff (y : V3) : V3 →L[ℝ] V3 := ContinuousLinearMap.pi
  ![coord 0, y 2 • coord 1 + y 1 • coord 2, coord 2]

theorem paper_first_variation (σ : ℝ) (hs : σ^2=1) (y v : V3)
    (h0 : 0 < y 2) (h1 : y 2 < 1) :
    terminalCovector σ (inverseSource (paperSource y)) (fderiv ℝ (paperEndpoint σ) y v) = v 0 := by
  have hp : HasFDerivAt paperSource (paperSourceDiff y) y := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasFDerivAt_apply 0 y
    · exact (hasFDerivAt_apply 2 y).mul (hasFDerivAt_apply 1 y)
    · exact hasFDerivAt_apply 2 y
  have hd := rectified_deriv σ (paperSource y) h0 h1
  rw [paperEndpoint, fderiv_comp y hd.differentiableAt hp.differentiableAt,
    ContinuousLinearMap.comp_apply, hp.fderiv, rectified_first_variation σ hs (paperSource y) _ h0 h1]
  rfl

theorem paper_kernel_time (σ : ℝ) (hs : σ^2=1) (y v : V3)
    (h0 : 0 < y 2) (h1 : y 2 < 1) (hv : fderiv ℝ (paperEndpoint σ) y v = 0) : v 0 = 0 := by
  simpa [hv] using (paper_first_variation σ hs y v h0 h1).symm

/-- The angular columns span the image of the fixed-time tangent plane. -/
theorem paper_rank (σ : ℝ) (hs : σ^2=1) (y : V3) (h0 : 0 < y 2) (h1 : y 2 < 1) :
    let D := (fderiv ℝ (paperEndpoint σ) y).toLinearMap
    let W := (LinearMap.ker (coord 0).toLinearMap).map D
    Module.finrank ℝ (LinearMap.range D) = Module.finrank ℝ W + 1 := by
  intro D W
  let e : V3 := ![1,0,0]
  have he : e 0 = 1 := rfl
  have hn : D e ∉ W := by
    rintro ⟨v,hv,heq⟩
    change v 0 = 0 at hv
    have h := congrArg (terminalCovector σ (inverseSource (paperSource y))) heq
    change terminalCovector _ _ (fderiv ℝ _ y v) = terminalCovector _ _ (fderiv ℝ _ y e) at h
    rw [paper_first_variation σ hs y v h0 h1, paper_first_variation σ hs y e h0 h1, he, hv] at h
    norm_num at h
  have hr : LinearMap.range D = W ⊔ Submodule.span ℝ {D e} := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      apply Submodule.mem_sup.mpr
      refine ⟨D (v - v 0 • e), ⟨_, ?_, rfl⟩, v 0 • D e,
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), ?_⟩
      · change (v - v 0 • e) 0 = 0
        simp [he]
      · simp
    · apply sup_le
      · rintro _ ⟨v,_,rfl⟩
        exact ⟨v,rfl⟩
      · apply Submodule.span_le.mpr
        intro x hx
        obtain rfl : x = D e := hx
        exact ⟨e,rfl⟩
  rw [hr, Submodule.finrank_sup_span_singleton hn]

end JacobiConcrete.AmplitudeChart
