import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.DerivativeTest

noncomputable section
namespace SE2Inverse.ZeroHeading.Scalar
open Filter Set
open scoped Topology ContDiff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def fiberDerivative (F : P×ℝ → ℝ) (z : P×ℝ) := deriv (fun x => F (z.1,x)) z.2

private theorem fiber_smooth {F : P×ℝ → ℝ} {z : P×ℝ} (h : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (fiberDerivative F) z := by
  have H : ContDiffAt ℝ ∞ (Function.uncurry (fun (t : P×ℝ) x => F (t.1,x))) (z,z.2) :=
    h.comp (f:=fun t : (P×ℝ)×ℝ => (t.1.1,t.2)) _ ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact (H.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

/-- A nondegenerate fiber minimum persists as a smooth graph of stationary
points, with positive fiber curvature throughout a neighborhood. -/
theorem moving_minimum [CompleteSpace P] {F : P×ℝ → ℝ} {p : P} {k : ℝ} (sm : ContDiffAt ℝ ∞ F (p,k))
    (stat : fiberDerivative F (p,k)=0) (pos : 0<fiberDerivative (fiberDerivative F) (p,k)) :
    ∃ c : P → ℝ, c p=k ∧ ContDiffAt ℝ ∞ c p ∧
      (∀ᶠ q in 𝓝 p, fiberDerivative F (q,c q)=0) ∧
      (∀ᶠ z in 𝓝 (p,k), fiberDerivative F z=0 ↔ c z.1=z.2) ∧
      ∀ᶠ z in 𝓝 (p,k), 0<fiberDerivative (fiberDerivative F) z := by
  let G := fiberDerivative F
  have H := fiber_smooth sm
  let L := fderiv ℝ G (p,k)
  have dy : L (0,1)≠0 := by
    have d := (H.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (l:=G)
      (f:=fun x : ℝ => (p,x)) k ((hasDerivAt_const k p).prodMk (hasDerivAt_id' k))
    exact d.deriv.symm.trans_ne pos.ne'
  have inv : (L.comp (ContinuousLinearMap.inr ℝ P ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L (0,1)) dy),?_⟩
    ext;change 1*L (0,1)=L (0,1);rw [one_mul]
  refine ⟨H.implicitFunction (by decide) inv,H.implicitFunction_apply_self (by decide) inv,
    H.contDiffAt_implicitFunction (by decide) inv,?_,?_,(fiber_smooth H).continuousAt.eventually (Ioi_mem_nhds pos)⟩
  · simpa only [stat] using H.eventually_apply_implicitFunction (by decide) inv
  · simpa only [stat] using H.eventually_apply_eq_iff_implicitFunction (by decide) inv

end SE2Inverse.ZeroHeading.Scalar
