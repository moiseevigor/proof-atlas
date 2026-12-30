import SE2Conjugate.CovectorChart

noncomputable section
open Real Set Filter
namespace JacobiConcrete.AmplitudeChart

/-- The two amplitudes and the modulus at the common endpoint in period n. -/
def seamJoin (n : ℕ) (k : ℝ) : V3 := ![π/2, π/2 + π + n*(2*π), k]

private theorem join_values (n : ℕ) (k : ℝ) :
    sin (seamJoin n k 0) = 1 ∧ cos (seamJoin n k 0) = 0 ∧
    sin (seamJoin n k 1) = -1 ∧ cos (seamJoin n k 1) = 0 := by
  change sin (π/2) = 1 ∧ cos (π/2) = 0 ∧ _ ∧ _
  simp only [seamJoin, Matrix.cons_val_one, Matrix.cons_val_zero, sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi, sin_pi_div_two, cos_pi_div_two]
  simp [sin_add, cos_add]

/-- Determinant of the actual endpoint with respect to the two amplitudes and k. -/
theorem seam_join_endpoint_det {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (jacobian (endpoint 1) (seamJoin n k)).det = 4*k^3/(1-k^2) := by
  obtain ⟨sa,ca,sb,cb⟩ := join_values n k
  rw [endpoint_det 1 (by norm_num) _ hk.1 hk.2]
  unfold bPolynomial compact speed
  simp only [sa,ca,sb,cb]
  change -(k^3) / ((1-k^2)*_*_) * _ = _
  have gap : 0 < 1-k^2 := by nlinarith [hk.1,hk.2]
  simp only [one_pow,neg_sq,mul_one,mul_zero,zero_mul,sub_zero,add_zero,zero_add]
  have sq := sq_sqrt gap.le
  simp only [show seamJoin n k 2 = k from rfl]
  field_simp [gap.ne', (sqrt_pos.2 gap).ne']
  ring_nf
  simp only [sq]
  ring

/-- The source chart has positive determinant in the same coordinates. -/
theorem seam_join_initial_det {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (jacobian (initialChart 1) (seamJoin n k)).det = 4/(k*(1-k^2)) := by
  obtain ⟨sa,_,sb,_⟩ := join_values n k
  rw [initialChart_det 1 (by norm_num) _ hk.1 hk.2]
  unfold speed
  simp only [sa,sb,neg_sq,one_pow,mul_one]
  change 4/(k*sqrt (1-k^2)*sqrt (1-k^2)) = _
  rw [mul_assoc, ←sq, sq_sqrt (by nlinarith [hk.1,hk.2])]

/-- At every join the ratio of the two Jacobians is m² for m=k². -/
theorem seam_join_det_ratio {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (jacobian (endpoint 1) (seamJoin n k)).det /
      (jacobian (initialChart 1) (seamJoin n k)).det = (k^2)^2 := by
  rw [seam_join_endpoint_det hk, seam_join_initial_det hk]
  field_simp [hk.1.ne',show 1-k^2≠0 by nlinarith [hk.1,hk.2]]

private theorem join_angle_strict (i : Fin 3) (z : V3) (h0 : 0 < z 2) (h1 : z 2 < 1) :
    HasStrictFDerivAt (angle i) (dAngle i z) z := by
  have hp := (hasStrictFDerivAt_apply (𝕜 := ℝ) 2 z).mul (hasStrictFDerivAt_apply (𝕜 := ℝ) i z).sin
  have h := (Real.hasStrictDerivAt_arcsin (sine_mem i z h0 h1).1.ne' (sine_mem i z h0 h1).2.ne).comp_hasStrictFDerivAt z hp
  refine h.congr_fderiv ?_
  ext v
  have he : Real.sqrt (1-(z 2*Real.sin (z i))^2) = speed (z 2) (z i) := by
    unfold speed
    congr 2
    ring
  simp [dAngle, coord, he]
  ring

theorem join_endpoint_strict (sigma : ℝ) (z : V3) (h0 : 0 < z 2) (h1 : z 2 < 1) :
    HasStrictFDerivAt (endpoint sigma) (dEndpoint sigma z) z := by
  have ha := join_angle_strict 0 z h0 h1
  have hw : HasStrictFDerivAt w (dW z) z := (((first_strict 1 z h0 h1).sub (first_strict 0 z h0 h1)).sub (second_strict 1 z h0 h1)).add (second_strict 0 z h0 h1)
  have hq : HasStrictFDerivAt q (dQ z) z := (hasStrictFDerivAt_apply (𝕜 := ℝ) 2 z).mul ((hasStrictFDerivAt_apply (𝕜 := ℝ) 0 z).cos.sub (hasStrictFDerivAt_apply (𝕜 := ℝ) 1 z).cos)
  apply hasStrictFDerivAt_pi.mpr
  intro i
  fin_cases i
  · have h := ((hq.mul ha.cos).add (hw.mul ha.sin)).const_mul sigma
    refine h.congr_fderiv ?_
    ext v
    simp [dX]
    ring
  · have h := ((hq.mul ha.sin).sub (hw.mul ha.cos)).const_mul sigma
    refine h.congr_fderiv ?_
    ext v
    simp [dY]
    ring
  · exact ha.sub (join_angle_strict 1 z h0 h1)

private theorem strict_equiv_of_det {f : V3 → V3} {z : V3} {D : V3 →L[ℝ] V3}
    (h : HasStrictFDerivAt f D z) (reg : (jacobian f z).det ≠ 0) :
    ∃ E : V3 ≃L[ℝ] V3, HasStrictFDerivAt f (E : V3 →L[ℝ] V3) z := by
  have unit : IsUnit D.toLinearMap.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← LinearMap.det_toMatrix']
    rw [← h.hasFDerivAt.fderiv]
    exact reg
  let E := (LinearMap.equivOfIsUnitDet (f := D.toLinearMap) unit).toContinuousLinearEquiv
  refine ⟨E,h.congr_fderiv ?_⟩
  ext v
  simp [E,LinearMap.equivOfIsUnitDet_apply]

/-- In the original positive-rotation time and covector coordinates, the
local endpoint has determinant m², and every sufficiently close target has
exactly one preimage in one fixed source neighborhood. -/
theorem seam_join_physical_local {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    let z := seamJoin n k
    let x := initialChart 1 z
    ∃ G : V3 → V3, (G ∘ initialChart 1) =ᶠ[nhds z] endpoint 1 ∧
      (jacobian G x).det = (k^2)^2 ∧
      ∃ U ∈ nhds x, ∀ᶠ q in nhds (endpoint 1 z), ∃! y, y ∈ U ∧ G y = q := by
  intro z x
  have gap : 0 < 1-k^2 := by nlinarith [hk.1,hk.2]
  have hi := initialChart_strict 1 z hk.1 hk.2
  have he := join_endpoint_strict 1 z hk.1 hk.2
  have di := seam_join_initial_det hk n
  have nonzero : (jacobian (initialChart 1) z).det ≠ 0 :=
    di.trans_ne (div_ne_zero (by norm_num) (mul_ne_zero hk.1.ne' gap.ne'))
  obtain ⟨E,hE⟩ := strict_equiv_of_det hi nonzero
  let inv := hE.localInverse (initialChart 1) E z
  let G := endpoint 1 ∘ inv
  have back : inv x = z := hE.localInverse_apply_image
  have matchG : G ∘ initialChart 1 =ᶠ[nhds z] endpoint 1 := by
    filter_upwards [hE.eventually_left_inverse] with t ht using congrArg (endpoint 1) ht
  have he' : HasStrictFDerivAt (endpoint 1) (dEndpoint 1 z) (inv x) := back ▸ he
  have g := he'.comp x hE.to_localInverse
  have gd : DifferentiableAt ℝ G x := g.hasFDerivAt.differentiableAt
  have eqn : jacobian G x * jacobian (initialChart 1) z = jacobian (endpoint 1) z := by
    rw [jacobian_eq_linearMatrix,jacobian_eq_linearMatrix,jacobian_eq_linearMatrix,←linearMatrix_comp]
    rw [← fderiv_comp z gd hi.hasFDerivAt.differentiableAt, matchG.fderiv_eq]
  have det := congrArg Matrix.det eqn
  rw [Matrix.det_mul] at det
  have signed : (jacobian G x).det = (k^2)^2 :=
    ((eq_div_iff nonzero).mpr det).trans (seam_join_det_ratio hk n)
  obtain ⟨H,hH⟩ := strict_equiv_of_det g (signed.trans_ne (pow_ne_zero _ (pow_ne_zero _ hk.1.ne')))
  let e := hH.toOpenPartialHomeomorph G
  have mem : x ∈ e.source := hH.mem_toOpenPartialHomeomorph_source
  have gx : G x = endpoint 1 z := congrArg (endpoint 1) back
  refine ⟨G,matchG,signed,e.source,e.open_source.mem_nhds mem,?_⟩
  rw [← gx]
  filter_upwards [e.open_target.mem_nhds (e.map_source mem)] with q hq
  refine ⟨e.symm q,⟨e.map_target hq,e.right_inv hq⟩,?_⟩
  exact fun y hy => e.injOn hy.1 (e.map_target hq) (hy.2.trans (e.right_inv hq).symm)

end JacobiConcrete.AmplitudeChart
