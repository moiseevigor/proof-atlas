import SE2Conjugate.FoldClockProjection
noncomputable section
namespace SE2Inverse
/-- Two coordinate derivatives determine the clock derivative along every
differentiable source path in the plane. -/
theorem fold_clock_plane {T U V : ℝ×ℝ → ℝ} {k a c A B : ℝ}
    (dt : DifferentiableAt ℝ T (k,a)) (du : DifferentiableAt ℝ U (k,a))
    (dv : DifferentiableAt ℝ V (k,a))
    (first : HasDerivAt (fun x => T (x,a)) (c*(A*deriv (fun x => U (x,a)) k+B*deriv (fun x => V (x,a)) k)) k)
    (second : HasDerivAt (fun x => T (k,x)) (c*(A*deriv (fun x => U (k,x)) a+B*deriv (fun x => V (k,x)) a)) a)
    (h : ℝ×ℝ) : fderiv ℝ T (k,a) h=c*(A*fderiv ℝ U (k,a) h+B*fderiv ℝ V (k,a) h) := by
  have x : HasDerivAt (fun x : ℝ => (x,a)) (1,0) k := (hasDerivAt_id' k).prodMk (hasDerivAt_const _ _)
  have y : HasDerivAt (fun x : ℝ => (k,x)) (0,1) a := (hasDerivAt_const a k).prodMk (hasDerivAt_id' a)
  have col {F : ℝ×ℝ → ℝ} (df : DifferentiableAt ℝ F (k,a)) :
      deriv (fun s => F (s,a)) k = fderiv ℝ F (k,a) (1,0) ∧
      deriv (fun s => F (k,s)) a = fderiv ℝ F (k,a) (0,1) :=
    ⟨(df.hasFDerivAt.comp_hasDerivAt k x).deriv,(df.hasFDerivAt.comp_hasDerivAt a y).deriv⟩
  have ex := (dt.hasFDerivAt.comp_hasDerivAt k x).unique first
  have ey := (dt.hasFDerivAt.comp_hasDerivAt a y).unique second
  rw [(col du).1,(col dv).1] at ex
  rw [(col du).2,(col dv).2] at ey
  have split : h=h.1 • ((1,0):ℝ×ℝ)+h.2 • ((0,1):ℝ×ℝ) := by ext <;> simp
  conv_lhs => rw [split,map_add,map_smul,map_smul,ex,ey]
  conv_rhs => rw [split,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  simp only [smul_eq_mul];ring
end SE2Inverse
