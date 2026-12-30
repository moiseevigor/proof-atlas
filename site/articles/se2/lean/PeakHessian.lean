import SE2Conjugate.MovingScalarMinimum
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace JacobiConcrete.HalfTurn
open Filter Set SE2Inverse.ZeroHeading.Scalar
open scoped Topology ContDiff

private theorem offset_column {F : ℝ×ℝ → ℝ} {z : ℝ×ℝ} (h : DifferentiableAt ℝ F z) :
    fiberDerivative F z=fderiv ℝ F z (0,1) :=
  (h.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv

/-- Differentiate one column of the differential along a curve. -/
theorem hessian_column_rate {F : ℝ×ℝ → ℝ} {p : ℝ → ℝ×ℝ} {q : ℝ×ℝ} {t : ℝ}
    (sm : ContDiffAt ℝ 2 F (p t)) (dp : HasDerivAt p q t) (v : ℝ×ℝ) :
    HasDerivAt (fun s => fderiv ℝ F (p s) v) (fderiv ℝ (fderiv ℝ F) (p t) q v) t := by
  have D := (sm.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  simpa [Function.comp_def] using (D.hasFDerivAt.comp_hasDerivAt t dp).clm_apply (hasDerivAt_const t v)

theorem peak_offset_hessian {F : ℝ×ℝ → ℝ} {t x : ℝ} (sm : ContDiffAt ℝ 2 F (t,x)) :
    fderiv ℝ (fderiv ℝ F) (t,x) (0,1) (0,1)=deriv (deriv (fun y => F (t,y))) x := by
  let p := fun y : ℝ => (t,y)
  have dp : HasDerivAt p (0,1) x := (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
  have E : deriv (fun y => F (t,y)) =ᶠ[𝓝 x] fun y => fderiv ℝ F (t,y) (0,1) := by
    filter_upwards [dp.continuousAt (sm.eventually (by decide))] with y hy
    change ContDiffAt ℝ 2 F (t,y) at hy
    exact offset_column (hy.differentiableAt (by decide))
  exact (hessian_column_rate (p:=p) sm dp (0,1)).deriv.symm.trans E.deriv_eq.symm

/-- The two time-direction Hessian entries are the ordinary partial derivatives
used for the coefficients b and c₂ in the critical scaling expansion. -/
theorem peak_time_hessian {F : ℝ×ℝ → ℝ} {t x : ℝ} (sm : ContDiffAt ℝ 2 F (t,x)) :
    let D := fderiv ℝ (fderiv ℝ F) (t,x)
    D (1,0) (0,1)=deriv (fun s => fiberDerivative F (s,x)) t ∧
    D (1,0) (1,0)=deriv (deriv (fun s => F (s,x))) t := by
  intro D
  let p := fun s : ℝ => (s,x)
  have dp (s : ℝ) : HasDerivAt p (1,0) s := (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
  have near : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 F (p s) := (dp t).continuousAt (sm.eventually (by decide))
  have mixed : (fun s => fiberDerivative F (s,x)) =ᶠ[𝓝 t] fun s => fderiv ℝ F (p s) (0,1) :=
    near.mono fun _ h => offset_column (h.differentiableAt (by decide))
  have pure : deriv (fun s => F (s,x)) =ᶠ[𝓝 t] fun s => fderiv ℝ F (p s) (1,0) :=
    near.mono fun s h => ((h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (dp s)).deriv
  exact ⟨(hessian_column_rate (p:=p) sm (dp t) (0,1)).deriv.symm.trans mixed.deriv_eq.symm,
    (hessian_column_rate (p:=p) sm (dp t) (1,0)).deriv.symm.trans pure.deriv_eq.symm⟩

/-- Differentiate the zero offset derivative, then differentiate the peak height.
The mixed Hessian terms agree by symmetry. -/
theorem stationary_height_hessian {F : ℝ×ℝ → ℝ} {c : ℝ → ℝ} {A : ℝ}
    (sm : ContDiffAt ℝ 2 F (0,c 0)) (sc : ContDiffAt ℝ 2 c 0)
    (stat : ∀ᶠ τ in 𝓝 0, fiberDerivative F (τ,c τ)=0) (pos : 0<A)
    (curv : deriv (deriv (fun x => F (0,x))) (c 0)= -2*A) :
    let D := fderiv ℝ (fderiv ℝ F) (0,c 0)
    let b := D (1,0) (0,1)
    let time2 := D (1,0) (1,0)
    deriv c 0=b/(2*A) ∧ deriv (deriv (fun τ => F (τ,c τ))) 0 / 2=time2/2+b^2/(4*A) := by
  intro D b time2
  let p := fun τ : ℝ => (τ,c τ)
  let v := deriv c 0
  have dp : HasDerivAt p (1,v) 0 := (hasDerivAt_id' 0).prodMk (sc.differentiableAt (by decide)).hasDerivAt
  have near : ∀ᶠ τ in 𝓝 0, ContDiffAt ℝ 2 F (p τ) := dp.continuousAt (sm.eventually (by decide))
  have split (u : ℝ) : ((1,u):ℝ×ℝ)=(1,0)+u • (0,1) := by ext <;> simp
  have S : (fun τ => fderiv ℝ F (p τ) (0,1)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [near,stat] with τ hs hz
    exact (offset_column (hs.differentiableAt (by decide))).symm.trans hz
  have constraint : D (1,v) (0,1)=0 := (hessian_column_rate (p:=p) sm dp (0,1)).unique
    ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq S)
  have xx : D (0,1) (0,1)= -2*A := (peak_offset_hessian sm).trans curv
  rw [split v,map_add,map_smul] at constraint
  change b+v*(D (0,1) (0,1))=0 at constraint
  rw [xx] at constraint
  have velocity : v=b/(2*A) := (eq_div_iff (by positivity)).mpr (by linarith only [constraint])
  have envelope : deriv (fun τ => F (p τ)) =ᶠ[𝓝 0] fun τ => fderiv ℝ F (p τ) (1,0) := by
    filter_upwards [near,sc.eventually (by decide),S] with τ hs hc hz
    have dc : HasDerivAt p (1,deriv c τ) τ := (hasDerivAt_id' τ).prodMk (hc.differentiableAt (by decide)).hasDerivAt
    have slope := ((hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt τ dc).deriv
    change deriv (fun s => F (p s)) τ = fderiv ℝ F (p τ) (1, deriv c τ) at slope
    rw [slope,split (deriv c τ),map_add,map_smul,hz,smul_zero,add_zero]
  have height := envelope.deriv_eq.trans (hessian_column_rate (p:=p) sm dp (1,0)).deriv
  change deriv (deriv (fun τ => F (p τ))) 0 = D (1,v) (1,0) at height
  rw [split v,map_add,map_smul] at height
  change deriv (deriv (fun τ => F (p τ))) 0 = time2+v*(D (0,1) (1,0)) at height
  have mixed : D (0,1) (1,0)=b := sm.isSymmSndFDerivAt (by norm_num) _ _
  refine ⟨velocity,?_⟩
  change deriv (deriv (fun τ => F (p τ))) 0 / 2 = _
  rw [height,mixed,velocity]
  field_simp
  ring

end JacobiConcrete.HalfTurn
