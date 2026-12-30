import SE2Conjugate.FoldMomentumLevel
noncomputable section
namespace SE2Inverse
open Real Set Filter
open scoped Topology

/-- The determinant oriented as in the effective-window proof. -/
def foldLevelDet (B V : ℝ×ℝ → ℝ) (p : ℝ×ℝ) :=
  fderiv ℝ B p (1,0)*fderiv ℝ V p (0,1)-fderiv ℝ B p (0,1)*fderiv ℝ V p (1,0)

/-- Slope derivative on a fixed-V graph, with the negative determinant
orientation in the manuscript. -/
theorem fold_level_graph_rate {B V : ℝ×ℝ → ℝ} {x : ℝ → ℝ} {y : ℝ}
    (dx : DifferentiableAt ℝ x y) (level : ∀ᶠ t in 𝓝 y, V (x t,t)=V (x y,y))
    (db : DifferentiableAt ℝ B (x y,y)) (dv : DifferentiableAt ℝ V (x y,y))
    (vx : fderiv ℝ V (x y,y) (1,0)≠0) :
    HasDerivAt (fun t => B (x t,t)) (-foldLevelDet B V (x y,y)/fderiv ℝ V (x y,y) (1,0)) y := by
  have path : HasDerivAt (fun t => (x t,t)) (deriv x y,1) y := dx.hasDerivAt.prodMk (hasDerivAt_id' y)
  have van := (dv.hasFDerivAt.comp_hasDerivAt (f:=fun t => (x t,t)) y path).unique
    ((hasDerivAt_const y _).congr_of_eventuallyEq level)
  apply (db.hasFDerivAt.comp_hasDerivAt (f:=fun t => (x t,t)) y path).congr_deriv
  have split : (deriv x y,(1:ℝ))=deriv x y • ((1,0):ℝ×ℝ)+(0,1) := by ext <;> simp
  rw [split,map_add,map_smul] at van ⊢
  simp only [smul_eq_mul] at van ⊢
  rw [eq_div_iff vx];unfold foldLevelDet
  linear_combination fderiv ℝ B (x y,y) (1,0)*van

/-- At a stationary slope the derivative of the denominator drops out.
The remaining numerator is the kernel derivative of the determinant. -/
theorem fold_level_stationary_curvature {B V : ℝ×ℝ → ℝ} {x : ℝ → ℝ} {y : ℝ}
    (level : ∀ᶠ t in 𝓝 y, V (x t,t)=V (x y,y))
    (regular : ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ B (x t,t) ∧
      DifferentiableAt ℝ V (x t,t) ∧ fderiv ℝ V (x t,t) (1,0)≠0)
    (detD : DifferentiableAt ℝ (foldLevelDet B V) (x y,y))
    (vxD : DifferentiableAt ℝ (fun t => fderiv ℝ V (x t,t) (1,0)) y)
    (stat : deriv (fun t => B (x t,t)) y=0) :
    deriv (deriv (fun t => B (x t,t))) y =
      foldLevelDet (foldLevelDet B V) V (x y,y)/(fderiv ℝ V (x y,y) (1,0))^2 := by
  let g := fun t => B (x t,t)
  let D := fun t => foldLevelDet B V (x t,t)
  let X := fun t => fderiv ℝ V (x t,t) (1,0)
  obtain ⟨dx,db,dv,vx⟩ := regular.self_of_nhds
  have first : deriv g =ᶠ[𝓝 y] fun t => -D t/X t := by
    filter_upwards [regular,level,eventually_eventually_nhds.mpr level] with t reg hit locally
    obtain ⟨r1,r2,r3,r4⟩ := reg
    exact (fold_level_graph_rate r1 (locally.mono fun s hs => hs.trans hit.symm) r2 r3 r4).deriv
  have z : D y=0 := by
    have eq := first.self_of_nhds
    change deriv (fun t => B (x t,t)) y= -D y/X y at eq
    rw [stat] at eq
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right vx)
  have rate := ((fold_level_graph_rate dx level detD dv vx).neg.div vxD.hasDerivAt vx).deriv
  change deriv (fun t => -D t/X t) y=_ at rate
  rw [first.deriv_eq,rate]
  change (-(-_/X y)*X y-(-D y)*deriv X y)/X y^2=_
  rw [z,neg_zero,zero_mul,sub_zero,neg_div,neg_neg,div_mul_cancel₀ _ vx]
end SE2Inverse
