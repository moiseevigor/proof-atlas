import SE2Conjugate.DilationBranches
import SE2Conjugate.DilationCriticalFactor

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter
open scoped Topology

/-- On the critical base target the original elliptic residual has a
quadratic zero with a strictly negative leading coefficient. -/
theorem critical_residual_slice {U V w ν : ℝ} (hu : 0<U) (hv : 0<V) (hw : 0<w)
    (hn : 0<ν) (ε : ℝ) :
    let R := sqrt (U^2+V^2)
    let r := U/R
    let m := targetThreshold U V w
    let t := sqrt (w*V/U)
    m∈Ioo (0:ℝ) 1 → 2*ν*completeGap m=R/sqrt (1+w^2) →
    ∃ B : ℝ → ℝ, ContinuousAt B t ∧ B t=8*ν*deriv completeGap m*r^2/(1+w^2) ∧
      0<B t ∧ ∀ x>0, dilationResidual U V w ν ε (0,x)= -(x-t)^2*B x := by
  intro R r m t hm root
  have rad : 0<R := sqrt_pos.mpr (by positivity)
  have rp : 0<r := div_pos hu rad
  have pos : 0<w*V/U := div_pos (mul_pos hw hv) hu
  have ht : 0<t := sqrt_pos.mpr pos
  have center : t^2=(V/R)*w/r := by
    dsimp only [t,r]
    rw [sq_sqrt pos.le]
    field_simp
  obtain ⟨B,hB,value,formula⟩ := critical_gap_factor (ν:=ν) rp ht center hm
  refine ⟨B,hB,value,?_,?_⟩
  · rw [value]
    have rate := (critical_gap_rate hm).2
    change 0<8*ν*deriv completeGap m*r^2/(1+w^2)
    positivity
  · intro x hx
    rw [show dilationResidual U V w ν ε (0,x)=_ from dilation_residual_zero_slice hu hv w ν ε hx]
    have F := formula x hx
    change 2*ν*(completeGap (limitingModulus r (V/R) w x)-completeGap m)=(x-t)^2*B x at F
    change R/sqrt (1+w^2)-2*ν*completeGap (limitingModulus r (V/R) w x) = _
    rw [←root]
    linarith only [F]

theorem critical_residual_maximum {U V w ν : ℝ} (hu : 0<U) (hv : 0<V) (hw : 0<w)
    (hn : 0<ν) (ε : ℝ) (hm : targetThreshold U V w∈Ioo (0:ℝ) 1)
    (root : 2*ν*completeGap (targetThreshold U V w)=sqrt (U^2+V^2)/sqrt (1+w^2)) :
    let t := sqrt (w*V/U)
    let H := fun x => dilationResidual U V w ν ε (0,x)
    H t=0 ∧ HasDerivAt H 0 t ∧ ∀ᶠ x in 𝓝[≠] t, H x<0 := by
  intro t H
  have ht : 0<t := sqrt_pos.mpr (div_pos (mul_pos hw hv) hu)
  obtain ⟨B,cont,_,pos,form⟩ := critical_residual_slice hu hv hw hn ε hm root
  have atCenter : H t=0 := by simpa [H,t] using form t ht
  have good : ∀ᶠ x in 𝓝 t, 0<B x := cont.eventually (lt_mem_nhds pos)
  refine ⟨atCenter,?_,?_⟩
  · rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field]
    have lim : Tendsto (fun x => -(x-t)*B x) (𝓝 t) (𝓝 0) := by
      simpa using (((continuous_id.tendsto t).sub_const t).neg.mul cont.tendsto)
    apply (lim.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds] with x ne hx
    change x ≠ t at ne
    change -(x-t)*B x=(H x-H t)/(x-t)
    rw [atCenter,show H x= -(x-t)^2*B x from form x hx]
    field_simp [sub_ne_zero.mpr ne]
    ring
  · filter_upwards [good.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      (lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds] with x positive ne hx
    change x ≠ t at ne
    change dilationResidual _ _ _ _ _ _ < 0
    rw [form x hx]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) positive

/-- The critical root is the only one on the entire admissible zero-scale slice. -/
theorem critical_slice_root_iff {U V w ν x : ℝ} (hu : 0<U) (hv : 0<V) (hw : 0<w)
    (hn : 0<ν) (ε : ℝ) (hx : 0<x) :
    let R := sqrt (U^2+V^2)
    let m := targetThreshold U V w
    let M := limitingModulus (U/R) (V/R) w x
    m∈Ioo (0:ℝ) 1 → M∈Ioo (0:ℝ) 1 → 2*ν*completeGap m=R/sqrt (1+w^2) →
    (dilationResidual U V w ν ε (0,x)=0 ↔ x=sqrt (w*V/U)) := by
  intro R m M hm hM root
  have rad : 0<R := sqrt_pos.mpr (by positivity)
  have coord : (V/R)*w/(U/R) = w*V/U := by field_simp
  have char := (dilation_threshold_roots (div_pos hu rad) (div_pos hv rad) hw hx).2
  rw [coord] at char
  rw [show dilationResidual U V w ν ε (0,x)=_ from dilation_residual_zero_slice hu hv w ν ε hx]
  change R/sqrt (1+w^2)-2*ν*completeGap M=0 ↔ _
  constructor
  · intro h
    obtain ⟨_,_,unique⟩ := dilation_limit_unique hn (div_pos rad (sqrt_pos.mpr (by positivity : 0<1+w^2)))
    exact char.mp ((unique M ⟨hM,by linarith only [h]⟩).trans (unique m ⟨hm,root⟩).symm)
  · intro h
    have eqn : M=m := char.mpr h
    rw [eqn,root,sub_self]

end JacobiConcrete.HalfTurn
