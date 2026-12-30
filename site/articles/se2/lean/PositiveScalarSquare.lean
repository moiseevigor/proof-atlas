import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Filter Real
namespace SE2Inverse.ZeroHeading.Scalar

theorem positive_square {U : ℝ → ℝ} {k : ℝ} (hU : AnalyticAt ℝ U k)
    (stat : deriv U k=0) (pos : 0<deriv (deriv U) k) (minimum : IsLocalMin U k) :
    ∃ (d : ℝ) (u v : ℝ → ℝ), 0<d ∧ u k=0 ∧ HasStrictDerivAt u d k ∧ HasStrictDerivAt v d⁻¹ 0 ∧
      (∀ᶠ x in nhds k, v (u x)=x) ∧ (∀ᶠ y in nhds 0, u (v y)=y) ∧
      ∀ᶠ x in nhds k, U x=U k+(u x)^2 := by
  have shifted : AnalyticAt ℝ (fun x => U x-U k) k := hU.sub analyticAt_const
  have order : analyticOrderAt (fun x => U x-U k) k=2 := by
    have simple := hU.deriv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero stat pos.ne'
    rw [← hU.analyticOrderAt_deriv_add_one,simple]
    norm_num
  obtain ⟨g,hg,nz,factor⟩ := (shifted.analyticOrderAt_eq_natCast (n:=2)).mp order
  have gp : 0<g k := by
    by_contra! h
    have neg := hg.continuousAt.eventually_lt_const (lt_of_le_of_ne h nz)
    have impossible : ∀ᶠ x in nhdsWithin k (Set.Ioi k), False := by
      filter_upwards [neg.filter_mono nhdsWithin_le_nhds, factor.filter_mono nhdsWithin_le_nhds,
        minimum.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx fx low right
      change U x-U k=(x-k)^2*g x at fx
      change U k≤U x at low
      exact (sub_nonneg.mpr low).not_gt (fx ▸ mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr right)) hx)
    exact impossible.exists.elim fun _ h => h
  let u := fun x => (x-k)*sqrt (g x)
  have uk : u k=0 := by simp [u]
  have dp := sqrt_pos.mpr gp
  have dg := (show ContDiffAt ℝ 1 g k from hg.contDiffAt).hasStrictDerivAt (by decide)
  have du : HasStrictDerivAt u (sqrt (g k)) k := by
    have lin : HasStrictDerivAt (fun x : ℝ => x-k) 1 k := (hasStrictDerivAt_id k).sub_const k
    simpa [u,Pi.mul_def] using lin.mul (dg.sqrt gp.ne')
  let v := du.localInverse u (sqrt (g k)) k dp.ne'
  refine ⟨_,u,v,dp,uk,du,?_,du.eventually_left_inverse dp.ne',?_,?_⟩
  · simpa only [←uk] using du.to_localInverse dp.ne'
  · simpa only [←uk] using du.eventually_right_inverse dp.ne'
  filter_upwards [factor,hg.continuousAt.eventually (Ioi_mem_nhds gp)] with x fx hx
  change U x-U k=(x-k)^2*g x at fx
  dsimp only [u]
  rw [mul_pow,sq_sqrt hx.le]
  linarith

end SE2Inverse.ZeroHeading.Scalar
