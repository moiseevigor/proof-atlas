import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace JacobiConcrete.HalfTurn
open Filter Set
open scoped Topology

/-- Recover the Hessian from a continuous quadratic factor without differentiating that factor. -/
theorem square_factor_curvature {H B : ℝ → ℝ} {t : ℝ} (smooth : ContDiffAt ℝ 2 H t)
    (zero : H t=0) (stationary : deriv H t=0) (cont : ContinuousAt B t)
    (factor : ∀ᶠ x in 𝓝 t, H x= -(x-t)^2*B x) :
    deriv (deriv H) t= -2*B t := by
  let l := 𝓝[≠] t
  have d2 : DifferentiableAt ℝ (deriv H) t := by
    have d1 : ContDiffAt ℝ 1 (deriv H) t := smooth.derivWithin (by norm_num)
    exact d1.differentiableAt (by decide)
  have slope := d2.hasDerivAt.tendsto_slope
  rw [slope_fun_def_field] at slope
  simp only [stationary,sub_zero] at slope
  have rate : Tendsto (fun x => deriv H x/(2*(x-t))) l (𝓝 (deriv (deriv H) t/2)) := by
    simpa only [div_div, mul_comm] using slope.div_const 2
  have dh : ∀ᶠ x in l, HasDerivAt H (deriv H x) x := by
    filter_upwards [(smooth.eventually (by decide)).filter_mono nhdsWithin_le_nhds] with x hx
    exact (hx.differentiableAt (by decide)).hasDerivAt
  have dg (x : ℝ) : HasDerivAt (fun z => (z-t)^2) (2*(x-t)) x := by
    simpa [Pi.pow_def] using ((hasDerivAt_id' x).sub_const t).pow 2
  have nz : ∀ᶠ x in l, 2*(x-t)≠0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx)
  have hlim : Tendsto H l (𝓝 (H t)) := smooth.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [zero] at hlim
  have glim : Tendsto (fun x => (x-t)^2) l (𝓝 0) := by
    simpa using ((dg t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have computed := HasDerivAt.lhopital_zero_nhdsNE dh (.of_forall dg) nz hlim glim rate
  have direct : Tendsto (fun x => H x/(x-t)^2) l (𝓝 (-B t)) := by
    apply (cont.tendsto.neg.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [factor.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x eqn hx
    change x≠t at hx
    rw [eqn]
    field_simp [sub_ne_zero.mpr hx]
  linarith only [tendsto_nhds_unique computed direct]

end JacobiConcrete.HalfTurn
