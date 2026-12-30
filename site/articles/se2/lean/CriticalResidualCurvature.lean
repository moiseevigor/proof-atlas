import SE2Conjugate.DilationCriticalSlice
import SE2Conjugate.CriticalSquareCurvature

noncomputable section
namespace JacobiConcrete.HalfTurn
open Filter Set Real
open scoped Topology ContDiff

theorem critical_target_analytic {U V w ν : ℝ} (hu : 0<U) (hv : 0<V) (hw : 0<w)
    (sector : w*V<U) (ε : ℝ) (hm : targetThreshold U V w∈Ioo (0:ℝ) 1) :
    ContDiffAt ℝ ω (dilationResidual U V w ν ε) (0,sqrt (w*V/U)) := by
  let R := sqrt (U^2+V^2)
  let t := sqrt (w*V/U)
  have rp : 0<R := sqrt_pos.mpr (by positivity)
  have pos := div_pos (mul_pos hw hv) hu
  have ht : 0<t := sqrt_pos.mpr pos
  have lt1 : t<1 := by
    have eqn : t^2=w*V/U := sq_sqrt pos.le
    nlinarith [(div_lt_one hu).mpr sector]
  have th := (dilation_threshold_roots (div_pos hu rp) (div_pos hv rp) hw ht).2
  have coord : (V/R)*w/(U/R) = w*V/U := by field_simp
  rw [coord] at th
  have M := (dilation_zero_scale (w:=w) hu hv ht).1
  apply dilation_residual_analytic hu hv ⟨ht,lt1⟩
  change dilationMu U V w t=limitingModulus (U/R) (V/R) w t at M
  rw [M,th.mpr rfl]
  exact hm

theorem critical_residual_curvature {U V w ν : ℝ} (hu : 0<U) (hv : 0<V) (hw : 0<w)
    (hn : 0<ν) (sector : w*V<U) (ε : ℝ) (hm : targetThreshold U V w∈Ioo (0:ℝ) 1)
    (root : 2*ν*completeGap (targetThreshold U V w)=sqrt (U^2+V^2)/sqrt (1+w^2)) :
    let t := sqrt (w*V/U)
    let H := fun x => dilationResidual U V w ν ε (0,x)
    let A := 8*ν*deriv completeGap (targetThreshold U V w)*(U/sqrt (U^2+V^2))^2/(1+w^2)
    deriv (deriv H) t= -2*A ∧ 0<A := by
  intro t H A
  have ht : 0<t := sqrt_pos.mpr (div_pos (mul_pos hw hv) hu)
  obtain ⟨B,cont,value,pos,factor⟩ := critical_residual_slice hu hv hw hn ε hm root
  obtain ⟨zero,d,_⟩ := critical_residual_maximum hu hv hw hn ε hm root
  have sm := critical_target_analytic (ν:=ν) hu hv hw sector ε hm
  have c2 : ContDiffAt ℝ 2 H t := by
    exact (sm.of_le (by decide : (2:ℕ∞ω)≤ω)).comp t (contDiffAt_const.prodMk contDiffAt_id)
  have eqn := square_factor_curvature c2 zero d.deriv cont ((lt_mem_nhds ht).mono factor)
  exact ⟨eqn.trans (by rw [value]),pos.trans_eq value⟩

end JacobiConcrete.HalfTurn
