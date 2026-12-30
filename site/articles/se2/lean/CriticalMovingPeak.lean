import SE2Conjugate.AnalyticPeakGraph
import SE2Conjugate.CriticalResidualCurvature

noncomputable section
namespace JacobiConcrete.HalfTurn
open Filter Set Real SE2Inverse.ZeroHeading.Scalar
open scoped Topology ContDiff

theorem critical_moving_peak {U V w ν : ℝ} (hu : 0<U) (hv : 0<V) (hw : 0<w)
    (hn : 0<ν) (sector : w*V<U) (ε : ℝ) (hm : targetThreshold U V w∈Ioo (0:ℝ) 1)
    (root : 2*ν*completeGap (targetThreshold U V w)=sqrt (U^2+V^2)/sqrt (1+w^2)) :
    let t := sqrt (w*V/U)
    let H := dilationResidual U V w ν ε
    ∃ c : ℝ → ℝ, c 0=t ∧ ContDiffAt ℝ ω c 0 ∧
      (∀ᶠ τ in 𝓝 0, fiberDerivative H (τ,c τ)=0) ∧
      (∀ᶠ z in 𝓝 ((0,t) : ℝ×ℝ), fiberDerivative H z=0 ↔ c z.1=z.2) ∧
      ∀ᶠ z in 𝓝 ((0,t) : ℝ×ℝ), fiberDerivative (fiberDerivative H) z<0 := by
  intro t H
  have sm := critical_target_analytic (ν:=ν) hu hv hw sector ε hm
  have st := (critical_residual_maximum hu hv hw hn ε hm root).2.1.deriv
  obtain ⟨eqn,pos⟩ := critical_residual_curvature hu hv hw hn sector ε hm root
  apply analytic_peak_graph sm st
  change deriv (deriv (fun x => H (0,x))) t < 0
  rw [eqn]
  linarith only [pos]

/-- At the stationary center the derivative of the moving height is the
inverse-scale partial derivative, independently of the velocity of the peak. -/
theorem critical_height_rate {U V w ν : ℝ} (hu : 0<U) (hv : 0<V) (hw : 0<w)
    (hn : 0<ν) (sector : w*V<U) (ε : ℝ) (hm : targetThreshold U V w∈Ioo (0:ℝ) 1)
    (root : 2*ν*completeGap (targetThreshold U V w)=sqrt (U^2+V^2)/sqrt (1+w^2))
    {c : ℝ → ℝ} (base : c 0=sqrt (w*V/U)) (dc : DifferentiableAt ℝ c 0) :
    let H := dilationResidual U V w ν ε
    HasDerivAt (fun τ => H (τ,c τ)) (deriv (fun τ => H (τ,c 0)) 0) 0 := by
  intro H
  let D := fderiv ℝ H (0,c 0)
  have sm : ContDiffAt ℝ ω H (0,c 0) := base ▸ critical_target_analytic hu hv hw sector ε hm
  have DH := (sm.differentiableAt (by decide)).hasFDerivAt
  have col := DH.comp_hasDerivAt (c 0) ((hasDerivAt_const (c 0) (0:ℝ)).prodMk (hasDerivAt_id' (c 0)))
  have stationary := (critical_residual_maximum hu hv hw hn ε hm root).2.1
  have dy : D (0,1)=0 := col.unique (base ▸ stationary)
  have time := DH.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 (c 0)))
  have path := DH.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).prodMk dc.hasDerivAt)
  apply path.congr_deriv
  change D (1,deriv c 0)=deriv (fun τ => H (τ,c 0)) 0
  apply Eq.trans _ time.deriv.symm
  change D (1,deriv c 0)=D (1,0)
  rw [show ((1,deriv c 0):ℝ×ℝ)=(1,0)+(deriv c 0) • (0,1) by ext <;> simp]
  simp only [map_add,map_smul,dy,smul_zero,add_zero]

end JacobiConcrete.HalfTurn
