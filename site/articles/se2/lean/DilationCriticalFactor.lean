import SE2Conjugate.DilationPolynomial
import Mathlib.Analysis.Calculus.DSlope

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter
open scoped Topology

theorem critical_modulus_square {r β w t x : ℝ} (hr : 0<r) (hx : 0<x)
    (ht : t^2=β*w/r) :
    limitingModulus r β w x-thresholdModulus r β w =
    (x-t)^2*(r^2*(1+t/x)^2/(1+w^2)) := by
  rw [dilation_square hr hx, ←ht]
  unfold dilationCoordinate
  field_simp
  ring

theorem critical_gap_rate {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    HasDerivAt completeGap (2*Floquet.E (sqrt m)/(1-m)/4) m ∧ 0 < deriv completeGap m := by
  have D : HasDerivAt completeGap (2*Floquet.E (sqrt m)/(1-m)/4) m := by
    apply ((Seam.drift_derivative hm).div_const 4).congr_of_eventuallyEq
    filter_upwards with q
    change K _-E _=4*(K _-E _)/4
    ring
  have Epos := completeSecond_ge_one (show sqrt m∈Ioo (0:ℝ) 1 from
    ⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩)
  change 1 ≤ Floquet.E (sqrt m) at Epos
  refine ⟨D,?_⟩
  rw [D.deriv]
  exact div_pos (div_pos (by linarith) (sub_pos.mpr hm.2)) (by norm_num)

/-- A divided difference gives an exact quadratic factor, including at the center. -/
theorem critical_gap_factor {r β w t ν : ℝ} (hr : 0<r) (ht : 0<t)
    (center : t^2=β*w/r) (hm : thresholdModulus r β w∈Ioo (0:ℝ) 1) :
    let m := thresholdModulus r β w
    let M := limitingModulus r β w
    ∃ B : ℝ → ℝ, ContinuousAt B t ∧ B t=8*ν*deriv completeGap m*r^2/(1+w^2) ∧
      ∀ x>0, 2*ν*(completeGap (M x)-completeGap m)=(x-t)^2*B x := by
  intro m M
  let C := fun x : ℝ => r^2*(1+t/x)^2/(1+w^2)
  have gap (x : ℝ) (hx : 0<x) : M x-m=(x-t)^2*C x := critical_modulus_square hr hx center
  have atCenter : M t=m := sub_eq_zero.mp (by simpa using gap t ht)
  let B := fun x => 2*ν*dslope completeGap m (M x)*C x
  have mc : ContinuousAt M t := by unfold M limitingModulus; fun_prop (disch := positivity)
  have cc : ContinuousAt C t := by unfold C; fun_prop (disch := positivity)
  have dc : ContinuousAt (dslope completeGap m) (M t) := by
    rw [atCenter]
    exact continuousAt_dslope_same.mpr (critical_gap_rate hm).1.differentiableAt
  refine ⟨B, (continuousAt_const.mul (dc.comp mc)).mul cc, ?_, ?_⟩
  · dsimp only [B,C]
    rw [atCenter,dslope_same,div_self ht.ne']
    ring
  · intro x hx
    have D := sub_smul_dslope completeGap m (M x)
    rw [smul_eq_mul,gap x hx] at D
    dsimp only [B]
    rw [←D]
    ring

end JacobiConcrete.HalfTurn
