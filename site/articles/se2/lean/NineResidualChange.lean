import SE2Conjugate.NineResidualRank

noncomputable section
namespace SE2Inverse.NineSource
open Real

/-- At the nine-source target the change from the U,V errors to the
manuscript residuals is a triangular row operation at each source point. -/
theorem nine_endpoint_residual_change {q d D a C S U V : ℝ} (hd : d ≠ 0) (hD : D ≠ 0) :
    let u := q*D/d
    let h := a*C/sqrt (S-a^2)
    let v := a+u*h
    (u-U)*(d/D) = q-U*d/D ∧ (v-V)-(u-U)*h = a+U*h-V := by
  dsimp only
  constructor
  · field_simp [hd,hD]
  · ring

/-- Source-dependent row factors introduce no derivative terms from their
variation at a common zero. This applies to d/D and a C/sqrt(S-a²). -/
theorem nine_residual_change_det {z : ℝ×ℝ} {u v b h : ℝ×ℝ → ℝ}
    (du : DifferentiableAt ℝ u z) (dv : DifferentiableAt ℝ v z)
    (db : DifferentiableAt ℝ b z) (dh : DifferentiableAt ℝ h z)
    (uz : u z = 0) (bp : 0 < b z) :
    let U := fderiv ℝ u z
    let V := fderiv ℝ v z
    let G := fderiv ℝ (fun p => b p*u p) z
    let H := fderiv ℝ (fun p => v p-h p*u p) z
    let old := U (1,0)*V (0,1)-U (0,1)*V (1,0)
    let newDet := G (1,0)*H (0,1)-G (0,1)*H (1,0)
    newDet = b z*old ∧ (newDet ≠ 0 ↔ old ≠ 0) := by
  intro U V G H old newDet
  have product (c : ℝ×ℝ → ℝ) (dc : DifferentiableAt ℝ c z) :
      fderiv ℝ (fun p => c p*u p) z = c z • U := by
    change fderiv ℝ (c*u) z = _
    simpa [U,uz] using (dc.hasFDerivAt.mul du.hasFDerivAt).fderiv
  have first : G = b z • U := product b db
  have second : H = V-h z • U := by
    have d := (dv.hasFDerivAt.sub (dh.hasFDerivAt.mul du.hasFDerivAt)).fderiv
    change fderiv ℝ (v-h*u) z = _
    simpa [V,U,uz] using d
  have eq : newDet = b z*old := by
    dsimp only [newDet,old]; rw [first,second]
    simp only [smul_apply,sub_apply,smul_eq_mul]
    ring
  exact ⟨eq,by rw [eq]; simp [bp.ne']⟩

/-- In the signed (a,S) plane the V error has this form for every first
endpoint coordinate U. Thus the scalar test applies directly to the U,V errors. -/
theorem nine_spatial_rank_iff {a : ℝ} (unit : |a| < 1) (hn : a ≠ 0)
    (u b : ℝ×ℝ → ℝ) (du : DifferentiableAt ℝ u (a,arcSinSq a))
    (db : DifferentiableAt ℝ b (a,arcSinSq a)) (uz : u (a,arcSinSq a) = 0)
    (bp : 0 < b (a,arcSinSq a)) :
    let z := (a,arcSinSq a)
    let h := fun p : ℝ×ℝ => |p.1| * sqrt (1-p.2)/sqrt (p.2-p.1^2)
    let v := fun p : ℝ×ℝ => p.1 + (u p+6)*h p - 3
    let U := fderiv ℝ u z
    let V := fderiv ℝ v z
    U (1,0)*V (0,1)-U (0,1)*V (1,0) ≠ 0 ↔
      deriv (fun t => -(b (t,arcSinSq t)*u (t,arcSinSq t))) a ≠ 0 := by
  intro z h v U V
  obtain ⟨rad, upper, _⟩ := nine_radicals_and_modulus unit hn
  have n₁ : 1-z.2 ≠ 0 := (sub_pos.mpr upper).ne'
  have n₂ : z.2-z.1^2 ≠ 0 := (sub_pos.mpr rad).ne'
  have n₃ : sqrt (z.2-z.1^2) ≠ 0 := (sqrt_pos.mpr (sub_pos.mpr rad)).ne'
  have absF : DifferentiableAt ℝ (fun p : ℝ×ℝ => |p.1|) z :=
    (differentiableAt_fst : DifferentiableAt ℝ Prod.fst z).abs hn
  have dh : DifferentiableAt ℝ h z := by dsimp only [h]; fun_prop (disch := assumption)
  have dv : DifferentiableAt ℝ v z := (differentiableAt_fst.add ((du.add_const 6).mul dh)).sub_const 3
  have changeDet := (nine_residual_change_det du dv db dh uz bp).2
  have same : (fun p => v p-h p*u p) = spatialResidual := by
    funext p; dsimp [v,h,spatialResidual]; ring
  rw [same] at changeDet
  exact changeDet.symm.trans ((nine_scalar_regular unit hn (fun p => b p*u p) (db.mul du)).2)

end SE2Inverse.NineSource
