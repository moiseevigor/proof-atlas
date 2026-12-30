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

theorem linear_height_limit {g : ℝ → ℝ} {L : ℝ} (zero : g 0=0) (dg : HasDerivAt g L 0) :
    Tendsto (fun τ => g τ/τ) (𝓝[≠] 0) (𝓝 L) := by
  simpa only [slope_fun_def_field,sub_zero,zero] using dg.tendsto_slope

theorem quadratic_height_limit {g : ℝ → ℝ} (sm : ContDiffAt ℝ 2 g 0)
    (zero : g 0=0) (stat : deriv g 0=0) :
    Tendsto (fun τ => g τ/τ^2) (𝓝[≠] 0) (𝓝 (deriv (deriv g) 0/2)) := by
  have d2 : ContDiffAt ℝ 1 (deriv g) 0 := sm.derivWithin (by norm_num)
  have slope := linear_height_limit stat ((d2.differentiableAt (by decide)).hasDerivAt)
  have dh : ∀ᶠ x in 𝓝[≠] (0:ℝ), HasDerivAt g (deriv g x) x := by
    filter_upwards [(sm.eventually (by decide)).filter_mono nhdsWithin_le_nhds] with x hx
    exact (hx.differentiableAt (by decide)).hasDerivAt
  have dg (x : ℝ) : HasDerivAt (fun z : ℝ => z^2) (2*x) x := by
    simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
  apply HasDerivAt.lhopital_zero_nhdsNE dh (.of_forall dg)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) hx
  · simpa only [zero] using sm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · simpa using (dg 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · simpa only [div_div,mul_comm] using slope.div_const 2

/-- A nonzero leading coefficient determines a strict sign throughout a punctured neighborhood. -/
theorem height_sign_cases {g : ℝ → ℝ} {L κ : ℝ} (sm : ContDiffAt ℝ 2 g 0)
    (zero : g 0=0) (dg : HasDerivAt g L 0) (quadratic : deriv (deriv g) 0/2=κ) :
    (L≠0 → ∀ᶠ τ in 𝓝[≠] (0:ℝ), 0<L*τ*g τ) ∧
    (L=0 → κ≠0 → ∀ᶠ τ in 𝓝[≠] (0:ℝ), 0<κ*g τ) := by
  constructor
  · intro hn
    have lim := (tendsto_const_nhds (x:=L)).mul (linear_height_limit zero dg)
    filter_upwards [lim.eventually (lt_mem_nhds (mul_self_pos.mpr hn)),self_mem_nhdsWithin] with τ pos ne
    change τ≠0 at ne
    change 0<L*(g τ/τ) at pos
    have h := mul_pos pos (sq_pos_of_ne_zero ne)
    calc 0 < (L*(g τ/τ))*τ^2 := h
         _ = L*τ*g τ := by field_simp
  · intro lin hn
    have lim := quadratic_height_limit sm zero (dg.deriv.trans lin)
    rw [quadratic] at lim
    have prod := (tendsto_const_nhds (x:=κ)).mul lim
    filter_upwards [prod.eventually (lt_mem_nhds (mul_self_pos.mpr hn)),self_mem_nhdsWithin] with τ positive ne
    change τ≠0 at ne
    change 0<κ*(g τ/τ^2) at positive
    have h := mul_pos positive (sq_pos_of_ne_zero ne)
    calc 0 < (κ*(g τ/τ^2))*τ^2 := h
         _ = κ*g τ := by field_simp

end JacobiConcrete.HalfTurn
