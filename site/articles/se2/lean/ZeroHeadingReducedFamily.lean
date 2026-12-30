import SE2Conjugate.ZeroHeadingLocalInverse
import SE2Conjugate.RealCellCurvature

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

abbrev HeadingData := (ℝ×ℝ)×ℝ

def reducedHorizontal (n : ℕ) (σ η : ℝ) (z : HeadingData) :=
  (fullCellChart n σ z.1.1 z.1.2 (midpointFromHeading n z.1.1 z.1.2 η z.2)).1

/-- Smoothness in all three reduced coordinates, including the heading. -/
theorem reduced_horizontal_smooth {k A η : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ha : sin A≠0)
    (hz : cos η=0) (n : ℕ) (σ : ℝ) :
    ContDiffAt ℝ ∞ (reducedHorizontal n σ η) ((k,A),0) := by
  let z : HeadingData := ((k,A),0)
  have pd : ContDiffAt ℝ ∞ (fun w : HeadingData => w.1) z := by fun_prop
  have fixed : ContDiffAt ℝ ∞ (fun w : HeadingData => (w.1.1,π/2)) z := by fun_prop
  obtain ⟨fa,ea⟩ := AnalyticElliptic.incomplete_analytic (w:=(k,A)) hk
  obtain ⟨fc,ec⟩ := AnalyticElliptic.incomplete_analytic (w:=(k,π/2)) hk
  have Q : ContDiffAt ℝ ∞ (fun w : HeadingData => cellQ n w.1.1 w.1.2) z :=
    ((contDiffAt_const.mul ((fc.contDiffAt.comp z fixed).sub (ec.contDiffAt.comp z fixed))).add
      (fa.contDiffAt.comp z pd)).sub (ea.contDiffAt.comp z pd)
  let m := fun w : HeadingData => midpointFromHeading n w.1.1 w.1.2 η w.2
  have sm : ContDiffAt ℝ ∞ m z := midpoint_heading_smooth hk ha hz n
  have rad (t : ℝ) := (radicand_pos k hk.1 hk.2 t).ne'
  have nz := (speed_pos k hk.1 hk.2 A).ne'
  change ContDiffAt ℝ ∞ (fun w : HeadingData =>
    ((σ*(cellQ n w.1.1 w.1.2*speed w.1.1 (m w)/speed w.1.1 w.1.2)),
    -σ*(-1)^n*cellV n w.1.1 w.1.2*sin (m w))) z
  unfold cellV speed
  fun_prop (disch := first | apply rad | exact nz)

end SE2Inverse.ZeroHeading
