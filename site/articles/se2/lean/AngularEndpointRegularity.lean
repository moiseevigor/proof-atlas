import SE2Conjugate.RectifiedEndpoint
import SE2Conjugate.UmbilicCoordinates

noncomputable section
namespace JacobiConcrete.AmplitudeChart
open Real Set
open scoped ContDiff

/-- The physical endpoint has a strict derivative in the original rotating
source coordinates (time, scaled initial phase, modulus). -/
theorem rectified_strict_at (σ : ℝ) (y : V3) (hk : y 2∈Ioo (0:ℝ) 1) :
    HasStrictFDerivAt (rectifiedEndpoint σ) (fderiv ℝ (rectifiedEndpoint σ) y) y := by
  let z := inverseSource y
  have hm : z 2=y 2 := inverse_source_modulus y hk.1 hk.2
  have hz : z 2∈Ioo (0:ℝ) 1 := hm ▸ hk
  have ae (i : Fin 3) : ContDiffAt ℝ 1 (angle i) z := by
    have mem := sine_mem i z hz.1 hz.2
    exact (contDiffAt_arcsin mem.1.ne' mem.2.ne).comp z (by fun_prop)
  have integrals (i : Fin 3) : ContDiffAt ℝ 1 (first i) z ∧ ContDiffAt ℝ 1 (second i) z := by
    let pair := fun v : V3 => (v 2,v i)
    have cp : ContDiffAt ℝ 1 pair z := by dsimp [pair];fun_prop
    obtain ⟨F,E⟩ := incomplete_integrals_smooth (z:=pair z) hz
    exact ⟨(F.of_le (by simp)).comp z cp,(E.of_le (by simp)).comp z cp⟩
  have wa : ContDiffAt ℝ 1 w z := (((integrals 1).1.sub (integrals 0).1).sub (integrals 1).2).add (integrals 0).2
  have qa : ContDiffAt ℝ 1 q z := by unfold q;fun_prop
  have ep : ContDiffAt ℝ 1 (endpoint σ) z := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact contDiffAt_const.mul ((qa.mul (ae 0).cos).add (wa.mul (ae 0).sin))
    · exact contDiffAt_const.mul ((qa.mul (ae 0).sin).sub (wa.mul (ae 0).cos))
    · exact (ae 0).sub (ae 1)
  have strict := ep.hasStrictFDerivAt (by decide)
  have combined := strict.comp y (inverse_source_strict y hk.1 hk.2)
  exact combined.hasFDerivAt.fderiv ▸ combined
end JacobiConcrete.AmplitudeChart
