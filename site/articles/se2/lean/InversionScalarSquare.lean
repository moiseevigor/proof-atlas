import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic

open Filter Real

namespace SE2.InversionChart

/-- A nondegenerate stationary scalar level is an analytic zero of order two
after subtracting its value. -/
theorem stationary_level_order {N : ℝ → ℝ} {a : ℝ} (hN : AnalyticAt ℝ N a)
    (stationary : deriv N a = 0) (curved : deriv (deriv N) a ≠ 0) :
    analyticOrderAt (fun t => N t - N a) a = 2 := by
  have simple := hN.deriv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero stationary curved
  rw [← hN.analyticOrderAt_deriv_add_one, simple]
  norm_num

/-- On one fixed scalar slice a nondegenerate stationary level admits a
signed square coordinate and a differentiable inverse germ. -/
theorem stationary_scalar_square {N : ℝ → ℝ} {a : ℝ} (hN : AnalyticAt ℝ N a)
    (stationary : deriv N a = 0) (curved : deriv (deriv N) a ≠ 0) :
    ∃ (e d : ℝ) (u v : ℝ → ℝ), e ^ 2 = 1 ∧ 0 < d ∧ u a = 0 ∧
      HasStrictDerivAt u d a ∧ HasStrictDerivAt v d⁻¹ 0 ∧
      (∀ᶠ t in nhds a, v (u t) = t) ∧ (∀ᶠ y in nhds 0, u (v y) = y) ∧
      ∀ᶠ t in nhds a, N t = N a + e * (u t)^2 := by
  have shifted : AnalyticAt ℝ (fun t => N t - N a) a := hN.sub analyticAt_const
  have order := stationary_level_order hN stationary curved
  obtain ⟨g, hg, nonzero, factor⟩ := (shifted.analyticOrderAt_eq_natCast (n := 2)).mp order
  obtain ⟨e, unit, pos⟩ : ∃ e : ℝ, e^2 = 1 ∧ 0 < e*g a := by
    rcases nonzero.lt_or_gt with neg | pos
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  let q := fun t => e * g t
  let u := fun t => (t-a) * sqrt (q t)
  have hq : AnalyticAt ℝ q a := analyticAt_const.mul hg
  have qpos : 0 < q a := pos
  have hu0 : u a = 0 := by simp [u]
  have loc : ∀ᶠ t in nhds a, 0 < q t := hq.continuousAt.eventually (Ioi_mem_nhds qpos)
  have hd : 0 < sqrt (q a) := sqrt_pos.2 qpos
  have hs : HasStrictDerivAt q (deriv q a) a :=
    (show ContDiffAt ℝ 1 q a from hq.contDiffAt).hasStrictDerivAt (by decide)
  have hu : HasStrictDerivAt u (sqrt (q a)) a := by
    have lin : HasStrictDerivAt (fun t : ℝ => t-a) 1 a := (hasStrictDerivAt_id a).sub_const a
    simpa [u, Pi.mul_def] using lin.mul (hs.sqrt qpos.ne')
  let v := hu.localInverse u (sqrt (q a)) a hd.ne'
  refine ⟨e, _, u, v, unit, hd, hu0, hu, ?_, hu.eventually_left_inverse hd.ne', ?_, ?_⟩
  · simpa only [← hu0] using hu.to_localInverse hd.ne'
  · simpa only [← hu0] using hu.eventually_right_inverse hd.ne'
  · filter_upwards [loc, factor] with t ht he
    change N t - N a = (t-a)^2 * g t at he
    dsimp only [u]
    rw [mul_pow, sq_sqrt ht.le]
    dsimp only [q]
    linear_combination he - (t-a)^2*g t*unit

end SE2.InversionChart
