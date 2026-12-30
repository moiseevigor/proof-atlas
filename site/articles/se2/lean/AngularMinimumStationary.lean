import SE2Conjugate.AngularThresholdMinimum
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology

/-- All four inequalities defining the angular domain are locally strict,
including the lower angle, whose formula divides by the squared modulus. -/
theorem angular_domain_neighborhood {w : ℝ} (hw : 0<w) {p : ℝ × ℝ} (hp : p∈angularDomain w) :
    angularDomain w∈𝓝 p := by
  let h := w^2/(1+w^2)
  have mp : 0<p.1 := (div_pos (sq_pos_of_pos hw) (by positivity)).trans hp.1
  have lower : ContinuousAt (fun x : ℝ × ℝ => arcsin (sqrt (h/x.1))) p :=
    continuous_arcsin.continuousAt.comp ((continuousAt_const.div continuous_fst.continuousAt mp.ne').sqrt)
  have floor := (lt_mem_nhds (show h<p.1 from hp.1))
  have top := (gt_mem_nhds (show p.1<1 from hp.2.1))
  have left := lower.eventually_lt continuous_snd.continuousAt hp.2.2.1
  have right := gt_mem_nhds (show p.2<π/2 from hp.2.2.2)
  filter_upwards [continuous_fst.continuousAt floor,continuous_fst.continuousAt top,left,continuous_snd.continuousAt right] with x hlo hhi al au
  exact ⟨hlo,hhi,al,au⟩

/-- At every minimizing angular point the derivative at fixed heading
vanishes, for every actual Fréchet derivative of the angular slope. -/
theorem angular_minimum_stationary {w : ℝ} (hw : 0<w) {p : ℝ × ℝ} (hp : p∈angularDomain w)
    (n : ℕ) (minimum : IsMinOn (fun x : ℝ × ℝ => angularSlope n (sqrt x.1) x.2 w) (angularDomain w) p)
    {L : (ℝ × ℝ) →L[ℝ] ℝ} (derivative : HasFDerivAt (fun x : ℝ × ℝ => angularSlope n (sqrt x.1) x.2 w) L p) :
    L=0 := (minimum.isLocalMin (angular_domain_neighborhood hw hp)).hasFDerivAt_eq_zero derivative
end JacobiConcrete.HalfTurn
