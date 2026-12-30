import SE2Conjugate.NineSourceArcs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
namespace SE2Inverse.NineSource
open Real Set Filter
open scoped Topology

/-- On the forced cosine branch, a C = |a| sqrt(1-S). -/
def spatialResidual (z : ℝ × ℝ) : ℝ :=
  z.1 + 6*|z.1| *sqrt (1-z.2)/sqrt (z.2-z.1^2) - 3

theorem nine_residual_on_arc {a : ℝ} (unit : |a| < 1) (hn : a ≠ 0) :
    spatialResidual (a, arcSinSq a) = 0 := by
  let S := arcSinSq a
  obtain ⟨rad, upper, _⟩ := nine_radicals_and_modulus unit hn
  have pos := sqrt_pos.mpr (sub_pos.mpr rad)
  have cp := sqrt_pos.mpr (sub_pos.mpr upper)
  let C := |a| * sqrt (1-S) / a
  have prod : a*C = |a| * sqrt (1-S) := by dsimp [C]; field_simp
  have cosine : C^2 = 1-S := by
    dsimp [C]; rw [div_pow,mul_pow,sq_abs,Real.sq_sqrt (sub_nonneg.mpr upper.le)]
    field_simp; rfl
  have orient : 0 < a*C := prod.symm ▸ mul_pos (abs_pos.mpr hn) cp
  have eq := (nine_signed_midpoint unit hn rad cosine).mpr ⟨rfl,orient⟩
  change a+6*|a| *sqrt (1-S)/sqrt (S-a^2)-3=0
  rw [mul_assoc, ←prod]
  linear_combination -eq

theorem nine_residual_transverse {a S : ℝ} (unit : |a| < 1) (hn : a ≠ 0)
    (rad : a^2 < S) (upper : S < 1) :
    let slope := -(6*|a| *(1-a^2))/(2*sqrt (1-S)*(sqrt (S-a^2))^3)
    HasDerivAt (fun t => spatialResidual (a,t)) slope S ∧ slope < 0 := by
  intro slope
  have h := sqrt_pos.mpr (sub_pos.mpr upper)
  have r := sqrt_pos.mpr (sub_pos.mpr rad)
  have d₁ := ((hasDerivAt_id' S).const_sub 1).sqrt (sub_pos.mpr upper).ne'
  have d₂ := ((hasDerivAt_id' S).sub_const (a^2)).sqrt (sub_pos.mpr rad).ne'
  have d := ((((d₁.const_mul (6*|a|)).div d₂ r.ne').const_add a).sub_const 3)
  have t := Real.sq_sqrt (sub_nonneg.mpr upper.le)
  have u := Real.sq_sqrt (sub_nonneg.mpr rad.le)
  constructor
  · apply d.congr_deriv
    dsimp [slope]
    field_simp [h.ne',r.ne']
    ring_nf
    rw [t,u]
    ring
  · have gap : 0 < 1-a^2 := by
      obtain ⟨lo,hi⟩ := abs_lt.mp unit
      nlinarith [mul_pos (sub_pos.mpr hi) (show 0<1+a by linarith)]
    dsimp [slope]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)

/-- Compute the coordinate determinant on the explicit zero graph of the
spatial residual. The remaining residual can be any differentiable function. -/
theorem nine_scalar_regular {a : ℝ} (unit : |a| < 1) (hn : a ≠ 0)
    (G : ℝ × ℝ → ℝ) (smooth : DifferentiableAt ℝ G (a,arcSinSq a)) :
    let z := (a,arcSinSq a)
    let L := fderiv ℝ G z
    let B := fderiv ℝ spatialResidual z
    let det := L (1,0)*B (0,1)-L (0,1)*B (1,0)
    det = -B (0,1)*deriv (fun u => -G (u,arcSinSq u)) a ∧
      (det ≠ 0 ↔ deriv (fun u => -G (u,arcSinSq u)) a ≠ 0) := by
  intro z L B det
  obtain ⟨rad, upper, _⟩ := nine_radicals_and_modulus unit hn
  have pos := sqrt_pos.mpr (sub_pos.mpr rad)
  have spatial : DifferentiableAt ℝ spatialResidual z := by
    have nz : z.1 ≠ 0 := hn
    have hl : 1-z.2 ≠ 0 := (sub_pos.mpr upper).ne'
    have hr : z.2-z.1^2 ≠ 0 := (sub_pos.mpr rad).ne'
    have hd : sqrt (z.2-z.1^2) ≠ 0 := pos.ne'
    have absF : DifferentiableAt ℝ (fun p : ℝ×ℝ => |p.1|) z :=
      (differentiableAt_fst : DifferentiableAt ℝ Prod.fst z).abs nz
    unfold spatialResidual
    fun_prop (disch := assumption)
  have den : 36*a^2+(3-a)^2 ≠ 0 := by positivity
  have arc : DifferentiableAt ℝ arcSinSq a := by unfold arcSinSq; fun_prop (disch := assumption)
  let t := deriv arcSinSq a
  have path := (hasDerivAt_id' a).prodMk arc.hasDerivAt
  have along : HasDerivAt (fun u => spatialResidual (u,arcSinSq u)) 0 a := by
    apply (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const unit,
      eventually_ne_nhds hn] with u hu nz
    exact nine_residual_on_arc hu nz
  have bdiff : HasFDerivAt spatialResidual B z := spatial.hasFDerivAt
  have ldiff : HasFDerivAt G L z := smooth.hasFDerivAt
  have bpath : HasDerivAt (fun u => spatialResidual (u,arcSinSq u)) (B (1,t)) a :=
    HasFDerivAt.comp_hasDerivAt (l:=spatialResidual) (l':=B) a bdiff path
  have flat : B (1,t) = 0 := bpath.unique along
  have rate : deriv (fun u => -G (u,arcSinSq u)) a = -L (1,t) :=
    (HasFDerivAt.comp_hasDerivAt (l:=G) (l':=L) a ldiff path).neg.deriv
  have normal := (nine_residual_transverse unit hn rad upper)
  have vertical := (hasDerivAt_const (arcSinSq a) a).prodMk (hasDerivAt_id' (arcSinSq a))
  have bvert : HasDerivAt (fun S => spatialResidual (a,S)) (B (0,1)) (arcSinSq a) :=
    HasFDerivAt.comp_hasDerivAt (l:=spatialResidual) (l':=B) _ bdiff vertical
  have neg : B (0,1) < 0 := (bvert.unique normal.1).symm ▸ normal.2
  have split (F : ℝ × ℝ →L[ℝ] ℝ) : F (1,t) = F (1,0)+t*F (0,1) := by
    rw [show ((1,t) : ℝ×ℝ) = (1,0)+t • ((0,1) : ℝ×ℝ) by ext <;> simp,
      map_add,map_smul]; rfl
  rw [split] at flat rate
  have eq : det = -B (0,1)*deriv (fun u => -G (u,arcSinSq u)) a := by
    dsimp only [det]; rw [rate]; linear_combination -L (0,1)*flat
  refine ⟨eq, ?_⟩
  rw [eq]
  simp [neg.ne]

end SE2Inverse.NineSource

