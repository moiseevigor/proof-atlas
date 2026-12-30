import SE2Conjugate.UmbilicGeometry
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace JacobiConcrete
open Set Real Filter
open scoped Topology ContDiff

private theorem smooth_integral_row {n : ℕ} {u v : ℝ × ℝ → ℝ} {z : ℝ×ℝ}
    (hu : ContDiffAt ℝ n u z) (hv : ContDiffAt ℝ n v z) :
    ContDiffAt ℝ n (fun p => integralDifferential (u p) (v p)) z := by
  let L : (ℝ×ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let R : (ℝ×ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have E (p) : integralDifferential (u p) (v p)=u p • L+v p • R := by
    apply ContinuousLinearMap.ext; intro x; rw [integralDifferential_apply]; rfl
  simp_rw [E]
  exact (hu.smul contDiffAt_const).add (hv.smul contDiffAt_const)

/-- The modulus derivatives close on F and E with smooth coefficients on the
open rotating interval. Joint smoothness follows by simultaneous induction. -/
theorem incomplete_integrals_smooth {z : ℝ×ℝ} (hk : z.1∈Ioo (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (fun w : ℝ×ℝ => firstIntegral w.1 w.2) z ∧
    ContDiffAt ℝ ∞ (fun w : ℝ×ℝ => secondIntegral w.1 w.2) z := by
  have dom : {w : ℝ×ℝ | w.1∈Ioo (0:ℝ) 1}∈𝓝 z := continuousAt_fst (Ioo_mem_nhds hk.1 hk.2)
  have D (n : ℕ) : ContDiffAt ℝ n (fun w : ℝ×ℝ => firstIntegral w.1 w.2) z ∧
      ContDiffAt ℝ n (fun w : ℝ×ℝ => secondIntegral w.1 w.2) z := by
    induction n with
    | zero =>
      exact ⟨contDiffAt_zero.mpr ⟨_,dom,fun w hw => (hasStrictFDerivAt_firstIntegral w.1 w.2 hw.1 hw.2).continuousAt.continuousWithinAt⟩,
        contDiffAt_zero.mpr ⟨_,dom,fun w hw => (hasStrictFDerivAt_secondIntegral w.1 w.2 hw.1 hw.2).continuousAt.continuousWithinAt⟩⟩
    | succ n ih =>
      have kp := hk.1.ne'
      have den : 1-z.1^2≠0 := by nlinarith [hk.1,hk.2]
      have prod := mul_ne_zero kp den
      have rad := (radicand_pos z.1 hk.1 hk.2 z.2).ne'
      have dn := (speed_pos z.1 hk.1 hk.2 z.2).ne'
      have sp : ContDiffAt ℝ n (fun w : ℝ×ℝ => speed w.1 w.2) z := by
        unfold speed; fun_prop (disch := assumption)
      obtain ⟨F,E⟩ := ih
      constructor
      · apply contDiffAt_succ_iff_hasFDerivAt.mpr
        refine ⟨_,⟨_,dom,fun w hw => (hasStrictFDerivAt_firstIntegral _ _ hw.1 hw.2).hasFDerivAt⟩,?_⟩
        apply smooth_integral_row
        · unfold firstModulusPrimitive boundaryTerm; fun_prop (disch := assumption)
        · unfold weight; fun_prop (disch := assumption)
      · apply contDiffAt_succ_iff_hasFDerivAt.mpr
        refine ⟨_,⟨_,dom,fun w hw => (hasStrictFDerivAt_secondIntegral _ _ hw.1 hw.2).hasFDerivAt⟩,?_⟩
        apply smooth_integral_row _ sp
        unfold secondModulusPrimitive; fun_prop (disch := assumption)
  exact ⟨contDiffAt_infty.mpr fun n => (D n).1,contDiffAt_infty.mpr fun n => (D n).2⟩

namespace Umbilic
open AmplitudeChart

def physicalV (y : V3) := (geometricTarget (y 2) (y 0) (y 1)).1.2

def regularCoordinates (k : ℝ) (y : V3) : V3 := ![physicalV y-physicalV ![π,π/2,k], y 1, y 2]

theorem physicalV_smooth {y : V3} (hk : y 2∈Ioo (0:ℝ) 1) : ContDiffAt ℝ ∞ physicalV y := by
  let pair := fun z : V3 => (z 2,z 0)
  have cp : ContDiffAt ℝ ∞ pair y := by dsimp [pair]; fun_prop
  obtain ⟨F,E⟩ := incomplete_integrals_smooth (z:=pair y) hk
  have f := F.comp y cp
  have e := E.comp y cp
  change ContDiffAt ℝ ∞ (fun z : V3 => firstIntegral (z 2) (z 0)) y at f
  change ContDiffAt ℝ ∞ (fun z : V3 => secondIntegral (z 2) (z 0)) y at e
  have rad := (radicand_pos _ hk.1 hk.2 (y 0)).ne'
  have den := (speed_pos _ hk.1 hk.2 (y 0)).ne'
  have sp : ContDiffAt ℝ ∞ (fun z : V3 => speed (z 2) (z 0)) y := by unfold speed; fun_prop (disch := assumption)
  let formula := fun z : V3 => z 2*(-(cos (z 0)*(firstIntegral (z 2) (z 0)-secondIntegral (z 2) (z 0)))-speed (z 2) (z 0)*sin (z 0))*sin (z 1)/speed (z 2) (z 0)
  have smooth : ContDiffAt ℝ ∞ formula y := by dsimp [formula]; fun_prop (disch := assumption)
  apply smooth.congr_of_eventuallyEq
  filter_upwards [(continuous_apply (2:Fin 3)).continuousAt (Ioo_mem_nhds hk.1 hk.2)] with w hw
  exact congrArg (fun z : (ℝ×ℝ)×ℝ => z.1.2) (geometric_target_components hw (w 0) (w 1))

theorem regular_coordinates_smooth (k : ℝ) {y : V3} (hk : y 2∈Ioo (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (regularCoordinates k) y := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (physicalV_smooth hk).sub contDiffAt_const
  · exact (coord 1).contDiff.contDiffAt
  · exact (coord 2).contDiff.contDiffAt

/-- The nonzero amplitude partial gives a local coordinate while B and k stay fixed. -/
theorem critical_regular_chart {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) :
    let a : V3 := ![π,π/2,k]
    ∃ e : OpenPartialHomeomorph V3 V3, (e : V3 → V3)=regularCoordinates k ∧
      a∈e.source ∧ ContDiffAt ℝ ∞ (e.symm : V3 → V3) (e a) ∧
      ∀ z∈e.target, physicalV (e.symm z)=physicalV a+z 0 ∧
        e.symm z 1=z 1 ∧ e.symm z 2=z 2 := by
  intro a
  let D := fderiv ℝ physicalV a
  have sm := (physicalV_smooth (y:=a) hk).differentiableAt (by simp)
  have line : HasDerivAt (fun t : ℝ => (![t,π/2,k] : V3)) (![1,0,0] : V3) π := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id' _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  have along : HasDerivAt (fun t => physicalV ![t,π/2,k]) (D ![1,0,0]) π :=
    HasFDerivAt.comp_hasDerivAt (l:=physicalV) π sm.hasFDerivAt line
  have axis : D ![1,0,0]=k := along.deriv.symm.trans (critical_regular_coordinate hk crit).1
  let L : V3 →L[ℝ] V3 := ContinuousLinearMap.pi ![D,coord 1,coord 2]
  have hL : HasFDerivAt (regularCoordinates k) L a := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact sm.hasFDerivAt.sub_const _
    · exact (coord 1).hasFDerivAt
    · exact (coord 2).hasFDerivAt
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have v1 : v 1=0 := congrFun hv 1
    have v2 : v 2=0 := congrFun hv 2
    have v0 : D v=0 := congrFun hv 0
    have split : v=v 0 • (![1,0,0] : V3) := by
      ext i
      fin_cases i <;> simp [v1,v2]
    rw [split,map_smul,axis] at v0
    have hz := (mul_eq_zero.mp v0).resolve_right hk.1.ne'
    ext i
    fin_cases i <;> assumption
  let E := (L.toLinearMap.linearEquivOfInjective inj rfl).toContinuousLinearEquiv
  have der : HasFDerivAt (regularCoordinates k) (E : V3 →L[ℝ] V3) a := by
    convert hL using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [E]
  have smooth := regular_coordinates_smooth k (y:=a) hk
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := smooth.toOpenPartialHomeomorph _ der hn
  refine ⟨e,rfl,smooth.mem_toOpenPartialHomeomorph_source der hn,smooth.to_localInverse der hn,?_⟩
  intro z hz
  have eq := e.right_inv hz
  have first : physicalV (e.symm z)-physicalV a=z 0 := congrFun eq 0
  exact ⟨by linarith,congrFun eq 1,congrFun eq 2⟩

end Umbilic
end JacobiConcrete
