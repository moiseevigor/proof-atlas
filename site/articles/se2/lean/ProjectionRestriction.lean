import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace SE2Caustic.Projection

abbrev Plane := ℝ × ℝ
abbrev Chart := Plane × ℝ

/-- The two columns of the restricted differential correspond to A and k. -/
def area (u v : Plane →L[ℝ] ℝ) : ℝ :=
  u (1, 0) * v (0, 1) - u (0, 1) * v (1, 0)

/-- Source tuples store ((A,k),B), but the manuscript orients columns as A,B,k. -/
def ambientDet (u v j : Chart →L[ℝ] ℝ) : ℝ :=
  Matrix.det !![u ((1,0),0), u ((0,0),1), u ((0,1),0);
                v ((1,0),0), v ((0,0),1), v ((0,1),0);
                j ((1,0),0), j ((0,0),1), j ((0,1),0)]

private theorem det_entries (a b c d e f g h i : ℝ) :
    Matrix.det !![a,b,c;d,e,f;g,h,i] =
      a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g := Matrix.det_fin_three _

private theorem splitRate (u : Chart →L[ℝ] ℝ) (e : Plane) (b : ℝ) :
    u (e,b) = u (e,0) + b * u ((0,0),1) := by
  have h : (e,b) = (e,0) + b • (((0,0),1) : Chart) := by ext <;> simp
  rw [h, map_add, map_smul]
  rfl

/-- Any differentiable local graph of J = 0 has the stated oriented area derivative. -/
theorem graph_restriction (U V J : Chart → ℝ) (B : Plane → ℝ) (p : Plane)
    (hu : DifferentiableAt ℝ U (p,B p)) (hv : DifferentiableAt ℝ V (p,B p))
    (hj : DifferentiableAt ℝ J (p,B p)) (hb : DifferentiableAt ℝ B p)
    (surface : (fun q => J (q,B q)) =ᶠ[nhds p] (fun _ => 0))
    (regular : fderiv ℝ J (p,B p) ((0,0),1) ≠ 0) :
    area (fderiv ℝ (fun q => U (q,B q)) p) (fderiv ℝ (fun q => V (q,B q)) p) =
      -ambientDet (fderiv ℝ U (p,B p)) (fderiv ℝ V (p,B p)) (fderiv ℝ J (p,B p)) /
        fderiv ℝ J (p,B p) ((0,0),1) := by
  have graph := (hasFDerivAt_id p (𝕜 := ℝ)).prodMk hb.hasFDerivAt
  have chain (F : Chart → ℝ) (h : DifferentiableAt ℝ F (p,B p)) (e : Plane) :
      fderiv ℝ (fun q => F (q,B q)) p e =
        fderiv ℝ F (p,B p) (e,0) + fderiv ℝ B p e * fderiv ℝ F (p,B p) ((0,0),1) := by
    exact (DFunLike.congr_fun (h.hasFDerivAt.comp p graph).fderiv e).trans
      (splitRate _ _ _)
  have tangent (e : Plane) := chain J hj e
  have zero : fderiv ℝ (fun q => J (q,B q)) p = 0 := by
    rw [surface.fderiv_eq]; simp
  have slope (e : Plane) :
      fderiv ℝ B p e = -fderiv ℝ J (p,B p) (e,0) / fderiv ℝ J (p,B p) ((0,0),1) := by
    apply (eq_div_iff regular).2
    have H := tangent e
    rw [zero] at H
    change 0 = _ at H
    linarith
  unfold area ambientDet
  rw [det_entries]
  simp only [chain U hu, chain V hv, slope]
  field_simp [regular]
  ring

theorem exists_graph_restriction (U V J : Chart → ℝ) (p : Plane) (b : ℝ)
    (hu : DifferentiableAt ℝ U (p,b)) (hv : DifferentiableAt ℝ V (p,b))
    (hj : ContDiffAt ℝ 1 J (p,b)) (onSurface : J (p,b) = 0)
    (regular : fderiv ℝ J (p,b) ((0,0),1) ≠ 0) :
    ∃ B : Plane → ℝ, B p = b ∧ ContDiffAt ℝ 1 B p ∧
      (fun q => J (q,B q)) =ᶠ[nhds p] (fun _ => 0) ∧
      area (fderiv ℝ (fun q => U (q,B q)) p) (fderiv ℝ (fun q => V (q,B q)) p) =
        -ambientDet (fderiv ℝ U (p,b)) (fderiv ℝ V (p,b)) (fderiv ℝ J (p,b)) /
          fderiv ℝ J (p,b) ((0,0),1) := by
  let L := fderiv ℝ J (p,b)
  have inv : (L.comp (ContinuousLinearMap.inr ℝ Plane ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L (0,1)) regular),?_⟩
    ext
    change 1 * L (0,1) = L (0,1)
    rw [one_mul]
  let B := hj.implicitFunction (by decide) inv
  have atp : B p = b := hj.implicitFunction_apply_self _ inv
  have smooth : ContDiffAt ℝ 1 B p := hj.contDiffAt_implicitFunction _ inv
  have surface : (fun q => J (q,B q)) =ᶠ[nhds p] (fun _ => 0) := by
    filter_upwards [hj.eventually_apply_implicitFunction (by decide) inv] with q h
    exact h.trans onSurface
  refine ⟨B, atp, smooth, surface, ?_⟩
  simpa only [atp] using graph_restriction U V J B p (by rwa [atp]) (by rwa [atp])
    (show DifferentiableAt ℝ J (p,B p) by rw [atp]; exact hj.differentiableAt (by decide))
    (smooth.differentiableAt (by decide)) surface (by rwa [atp])

theorem phase_partial {a b B : ℝ} (lower : 0 < B) (upper : B < Real.pi / 2)
    (gap : b < a) :
    HasDerivAt (fun x => a * Real.sin x ^ 2 + b * Real.cos x ^ 2)
      (2 * Real.sin B * Real.cos B * (a-b)) B ∧
      0 < 2 * Real.sin B * Real.cos B * (a-b) := by
  constructor
  · have ha := ((Real.hasDerivAt_sin B).pow 2).const_mul a
    have hc := ((Real.hasDerivAt_cos B).pow 2).const_mul b
    apply (ha.add hc).congr_deriv
    simp
    ring
  · have hs := Real.sin_pos_of_pos_of_lt_pi lower (by linarith : B < Real.pi)
    have hc := Real.cos_pos_of_mem_Ioo (show B ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith, upper⟩)
    positivity

theorem prefactor_pos {L x t y g : ℝ} (hL : 0 < L) (hx : 0 < x)
    (ht : 0 < t) (ht1 : t < 1) (hy : 0 < y) (hg : 0 < g) :
    0 < g^3*x^2*(L^2+L*y*(1-t+t*x)+L*t+y*t*x) := by
  have : 0 < 1-t := sub_pos.mpr ht1
  positivity

end SE2Caustic.Projection
