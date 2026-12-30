import SE2Conjugate.CriticalMovingPeak
import SE2Conjugate.PeakHessian

noncomputable section
namespace JacobiConcrete.HalfTurn
open Filter Set Real SE2Inverse.ZeroHeading.Scalar
open scoped Topology ContDiff

/-- On the unique critical graph the slope of the offset and the quadratic
height coefficient are determined by the Hessian of the original residual. -/
theorem critical_peak_coefficient {U V w ν : ℝ} (hu : 0<U) (hv : 0<V) (hw : 0<w)
    (hn : 0<ν) (sector : w*V<U) (ε : ℝ) (hm : targetThreshold U V w∈Ioo (0:ℝ) 1)
    (root : 2*ν*completeGap (targetThreshold U V w)=sqrt (U^2+V^2)/sqrt (1+w^2)) :
    let t := sqrt (w*V/U)
    let H := dilationResidual U V w ν ε
    let A := 8*ν*deriv completeGap (targetThreshold U V w)*(U/sqrt (U^2+V^2))^2/(1+w^2)
    let b := deriv (fun τ => fiberDerivative H (τ,t)) 0
    let c₂ := deriv (deriv (fun τ => H (τ,t))) 0 / 2
    ∃ c : ℝ → ℝ, c 0=t ∧ ContDiffAt ℝ ω c 0 ∧
      (∀ᶠ z in 𝓝 ((0,t) : ℝ×ℝ), fiberDerivative H z=0 ↔ c z.1=z.2) ∧
      deriv c 0=b/(2*A) ∧ deriv (deriv (fun τ => H (τ,c τ))) 0/2=c₂+b^2/(4*A) := by
  intro t H A b c₂
  obtain ⟨c,base,sc,stat,unique,_⟩ := critical_moving_peak hu hv hw hn sector ε hm root
  obtain ⟨curv,pos⟩ := critical_residual_curvature hu hv hw hn sector ε hm root
  have sm : ContDiffAt ℝ 2 H (0,c 0) := by
    rw [base]
    exact (critical_target_analytic hu hv hw sector ε hm).of_le (by decide)
  have rate : deriv (deriv (fun x => H (0,x))) (c 0)= -2*A := by rw [base]; exact curv
  have eqn := stationary_height_hessian sm (sc.of_le (by decide)) stat pos rate
  dsimp only at eqn
  obtain ⟨mixed,pure⟩ := peak_time_hessian sm
  rw [mixed,pure,base] at eqn
  exact ⟨c,base,sc,unique,eqn⟩

end JacobiConcrete.HalfTurn
