import SE2Conjugate.AngularThresholdSourceSmooth
import SE2Conjugate.AngularSlopeSmooth
import SE2Conjugate.AngularThresholdHierarchy
import SE2Conjugate.AngularMinimumStationary

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter
open scoped Topology ContDiff

theorem threshold_chart_smooth {x : ℝ × ℝ} (mem : x ∈ thresholdRectangle) :
    ContDiffAt ℝ ∞ thresholdChartSlope x :=
  (angular_slope_smooth 1 (by norm_num : (0:ℝ)<3/4) (threshold_rectangle_admissible mem)).comp
    (f:=thresholdSource) x (threshold_source_smooth mem)

/-- At the global threshold the full chart derivative vanishes, even when
the chart point lies on an edge of the artificial localization rectangle. -/
theorem threshold_chart_stationary {x : ℝ×ℝ} (mem : x∈thresholdRectangle)
    (attains : thresholdChartSlope x=angularThreshold 1 (3/4)) :
    fderiv ℝ thresholdChartSlope x=0 := by
  have phys := threshold_rectangle_admissible mem
  have admissible := (threshold_source_smooth mem).continuousAt
    (angular_domain_neighborhood (by norm_num : (0:ℝ)<3/4) phys)
  apply IsLocalMin.fderiv_eq_zero
  filter_upwards [admissible] with y hy
  change thresholdChartSlope x ≤ thresholdChartSlope y
  rw [attains]
  exact (angular_threshold_least Nat.zero_lt_one (by norm_num : (0:ℝ)<3/4)).2.2 _ hy
end JacobiConcrete.HalfTurn
