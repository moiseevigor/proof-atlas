import SE2Conjugate.PhysicalProjectionRestriction
import SE2Conjugate.ProjectionInjectivity

noncomputable section
namespace JacobiConcrete.ProjectionPhase
open Real Set SE2Caustic.Projection
open scoped Topology

/-- On the fundamental sheet the two squared observables really are U² and (V/U)². -/
theorem physical_projection_squares {k A B : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hp : firstIntegral k A ∈ Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1)
    (hb : B ∈ Ioo (0:ℝ) (π/2)) (hz : constraint k hk A B = 0) :
    let z : Chart := ((A,k),B)
    0 < chartU z ∧ (amplitudeU2 k A = chartU z ^ 2 ∧
      amplitudeH2 k A = (chartV z / chartU z)^2) ∧ 0 < chartV z := by
  intro z
  let J := full k hk.1 hk.2
  let p := firstIntegral k A
  let τ := firstIntegral k B
  have hs : 0 ≤ J.s τ := by
    change 0 ≤ sin (amplitude k _ _ (firstIntegral k B))
    rw [amplitude_integral]
    exact (sin_pos_of_pos_of_lt_pi hb.1 (lt_trans hb.2 (by linarith [Real.pi_pos]))).le
  have eq := patchUV_eq (J:=J) (p:=p) (τ:=τ) hp hz hs
  have u := congrArg Prod.fst eq
  have v := congrArg Prod.snd eq
  have cu : chartU z = J.toJacobiData.q p*J.d τ/J.d p := by
    unfold chartU
    rw [Umbilic.geometric_target_components hk]
    change _ = (p-secondIntegral k (amplitude k _ _ p))*speed k (amplitude k _ _ τ)/speed k (amplitude k _ _ p)
    simp only [p,τ,amplitude_integral]
    rfl
  have cv : chartV z = J.k*J.toJacobiData.f1 p*J.s τ/J.d p := by
    unfold chartV
    rw [Umbilic.geometric_target_components hk]
    change _ = k*(cos (amplitude k _ _ p)*(secondIntegral k (amplitude k _ _ p)-p)-
      speed k (amplitude k _ _ p)*sin (amplitude k _ _ p))*sin (amplitude k _ _ τ)/speed k (amplitude k _ _ p)
    simp only [p,τ,amplitude_integral]
    dsimp [z]
    ring
  have pu : (patchUV J p).1 = chartU z := u.trans cu.symm
  have pv : (patchUV J p).1 * J.patchSlope p = chartV z := v.trans cv.symm
  have pos : 0 < chartU z := by
    rw [cu]
    exact div_pos (mul_pos (J.toJacobiInit.q_pos (J.p0_pos.trans hp.1)) (J.d_pos τ)) (J.d_pos p)
  have slope : J.patchSlope p = chartV z / chartU z := by
    apply (eq_div_iff pos.ne').2
    rw [mul_comm,← pu]
    exact pv
  obtain ⟨sqU,sqH⟩ := patch_squares_eq hk hp
  have hu : patchU (scaledSource (k,A))=(patchUV J p).1 := dif_pos hk
  have hh : patchH (scaledSource (k,A))=J.patchSlope p := dif_pos hk
  have a : 0 < J.toJacobiData.a p := by simpa [JacobiFull.leftBracket] using (J.leftBracket 0).σa_pos hp
  have rad : 0 < 1-J.k^2 := by nlinarith [J.k_pos,J.k_lt_one]
  have hslope : 0 < J.patchSlope p := mul_pos
    (mul_pos (div_pos J.k_pos (sqrt_pos.mpr rad)) a) (sqrt_pos.mpr ((J.leftBracket 0).z_pos hp))
  exact ⟨pos,⟨sqU.trans (congrArg (·^2) (hu.trans pu)),sqH.trans (congrArg (·^2) (hh.trans slope))⟩,
    pv ▸ mul_pos (pu.symm ▸ pos) hslope⟩

/-- Changing target coordinates to U² and (V/U)² multiplies oriented area by 4V/U. -/
theorem squared_area_change (U V : Plane → ℝ) (p : Plane)
    (hu : DifferentiableAt ℝ U p) (hv : DifferentiableAt ℝ V p) (hn : U p ≠ 0) :
    area (fderiv ℝ (fun q => U q ^ 2) p) (fderiv ℝ (fun q => (V q/U q)^2) p) =
      (4*V p/U p)*area (fderiv ℝ U p) (fderiv ℝ V p) := by
  have du := hu.hasFDerivAt
  have dv := hv.hasFDerivAt
  let H := fun q => V q/U q
  have dh : DifferentiableAt ℝ H p := by simpa only [H,div_eq_mul_inv] using hv.fun_mul (hu.fun_inv hn)
  have E : (fun q => H q * U q) =ᶠ[nhds p] V := by
    filter_upwards [hu.continuousAt.eventually_ne hn] with q hq
    exact div_mul_cancel₀ _ hq
  have prod := (dh.hasFDerivAt.fun_mul du).fderiv
  have eq (v : Plane) : fderiv ℝ V p v =
      H p * fderiv ℝ U p v + U p * fderiv ℝ H p v := by
    rw [← E.fderiv_eq,prod]
    simp
  change area (fderiv ℝ (fun q => U q ^ 2) p) (fderiv ℝ (fun q => H q ^ 2) p) = _
  unfold area
  rw [(du.pow 2).fderiv,(dh.hasFDerivAt.pow 2).fderiv,eq,eq]
  simp
  dsimp only [H]
  field_simp [hn]
  ring

/-- With derivative columns ordered (k,A), the squared projection determinant
has the same sign as the ambient determinant when the physical slope is positive. -/
theorem ambient_to_squared_det {k A B : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hp : firstIntegral k A ∈ Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1)
    (hb : B ∈ Ioo (0:ℝ) (π/2)) (hz : constraint k hk A B = 0) :
    let p : Plane := (A,k)
    let z : Chart := (p,B)
    let j := fderiv ℝ chartJ z
    let Δ := ambientDet (fderiv ℝ chartU z) (fderiv ℝ chartV z) j
    deriv (fun v => amplitudeU2 v A) k * deriv (amplitudeH2 k) A -
      deriv (amplitudeU2 k) A * deriv (fun v => amplitudeH2 v A) k =
      (4 * chartV z / chartU z) * (Δ / j ((0,0),1)) := by
  intro p z j Δ
  let X := fun q : Plane => amplitudeU2 q.2 q.1
  let Y := fun q : Plane => amplitudeH2 q.2 q.1
  obtain ⟨_,b,atp,smooth,surface,orient⟩ := physical_restriction A B k hk hp hb hz
  let G := fun q : Plane => (q,b q)
  let U := chartU ∘ G
  let V := chartV ∘ G
  have gp : G p = z := Prod.ext rfl atp
  have gd : DifferentiableAt ℝ G p := differentiableAt_id.prodMk (smooth.differentiableAt (by decide))
  obtain ⟨u,v,_⟩ := physical_chart_smooth (z:=z) hk
  have du : DifferentiableAt ℝ U p := ((gp.symm ▸ u).differentiableAt (by decide)).comp p gd
  have dv : DifferentiableAt ℝ V p := ((gp.symm ▸ v).differentiableAt (by decide)).comp p gd
  have up : U p=chartU z := congrArg chartU gp
  have vp : V p=chartV z := congrArg chartV gp
  have pos : U p ≠ 0 := up.trans_ne (physical_projection_squares hk hp hb hz).1.ne'
  have swap : ContinuousAt (fun q : Plane => (q.2,q.1)) p := continuousAt_snd.prodMk continuousAt_fst
  have F := (hasStrictFDerivAt_firstIntegral k A hk.1 hk.2).continuousAt.comp (f := fun q : Plane => (q.2,q.1)) swap
  have move : ContinuousAt (fun q : Plane => (q.2,firstIntegral q.2 q.1)) p :=
    continuousAt_snd.prodMk F
  have dom := move.tendsto.eventually (patchSource_isOpen.mem_nhds (show ∃ h : k ∈ Ioo (0:ℝ) 1,
      firstIntegral k A ∈ Ioo (full k h.1 h.2).p0 (full k h.1 h.2).p1 from ⟨hk,hp⟩))
  have quad := smooth.continuousAt (isOpen_Ioo.mem_nhds (atp.symm ▸ hb))
  have near : ∀ᶠ q in 𝓝 p, X q = U q ^ 2 ∧ Y q = (V q/U q)^2 := by
    filter_upwards [dom,quad,surface] with q hq hB H
    obtain ⟨m,interior⟩ := hq
    have zero : constraint q.2 m q.1 (b q)=0 := by
      change chartJ (q,b q)=0 at H
      simpa only [chartJ,dif_pos m] using H
    exact (physical_projection_squares m interior hB zero).2.1
  have ex : X =ᶠ[𝓝 p] (fun q => U q ^ 2) := near.mono fun _ h => h.1
  have ey : Y =ᶠ[𝓝 p] (fun q => (V q/U q)^2) := near.mono fun _ h => h.2
  have dx : DifferentiableAt ℝ X p := (du.pow 2).congr_of_eventuallyEq ex
  have dh := dv.fun_mul (du.fun_inv pos)
  have dy : DifferentiableAt ℝ Y p := by
    apply DifferentiableAt.congr_of_eventuallyEq _ ey
    simpa only [div_eq_mul_inv] using (dh.hasFDerivAt.pow 2).differentiableAt
  have areaEq := squared_area_change U V p du dv pos
  rw [← ex.fderiv_eq, ← ey.fderiv_eq, up, vp] at areaEq
  change area (fderiv ℝ U p) (fderiv ℝ V p) = -Δ / j ((0,0),1) at orient
  rw [orient] at areaEq
  have alongA (f : Plane → ℝ) (D : DifferentiableAt ℝ f p) :
      deriv (fun a => f (a,k)) A = fderiv ℝ f p (1,0) :=
    (D.hasFDerivAt.comp_hasDerivAt A ((hasDerivAt_id' A).prodMk (hasDerivAt_const A k))).deriv
  have alongK (f : Plane → ℝ) (D : DifferentiableAt ℝ f p) :
      deriv (fun v => f (A,v)) k = fderiv ℝ f p (0,1) :=
    (D.hasFDerivAt.comp_hasDerivAt k ((hasDerivAt_const k A).prodMk (hasDerivAt_id' k))).deriv
  change deriv (fun v => X (A,v)) k * deriv (fun a => Y (a,k)) A -
    deriv (fun a => X (a,k)) A * deriv (fun v => Y (A,v)) k = _
  rw [alongA X dx,alongA Y dy,alongK X dx,alongK Y dy]
  unfold area at areaEq
  linear_combination -areaEq

theorem ambient_det_positive {k A B : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hp : firstIntegral k A ∈ Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1)
    (hb : B ∈ Ioo (0:ℝ) (π/2)) (hz : constraint k hk A B = 0) :
    let z : Chart := ((A,k),B)
    0 < ambientDet (fderiv ℝ chartU z) (fderiv ℝ chartV z) (fderiv ℝ chartJ z) := by
  intro z
  have positive := amplitude_projection_positive hk hp
  rw [ambient_to_squared_det hk hp hb hz] at positive
  have obs := physical_projection_squares hk hp hb hz
  have factor : 0 < 4*chartV z/chartU z := div_pos (mul_pos (by norm_num) obs.2.2) obs.1
  have phase := (physical_restriction A B k hk hp hb hz).1
  exact (div_pos_iff_of_pos_right phase).mp ((mul_pos_iff_of_pos_left factor).mp positive)

end JacobiConcrete.ProjectionPhase
