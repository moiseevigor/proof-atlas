import SE2Conjugate.DoubleFlipInterpolation

noncomputable section
namespace DoubleFlip
open Set Filter
open scoped Topology

/-- Extrapolating one step to zero costs at most fifteen times the
sample error. Only values at strictly positive displacements are used. -/
theorem positive_sample_extrapolation (e : Fin 4 → ℝ) {δ : ℝ} (hd : 0<δ)
    (samples : ∀ j : Fin 4, |cubicError e (j.val+1)|<δ) :
    ∀ j : Fin 4, |cubicError e j.val|<15*δ := by
  have h1 := abs_lt.mp (samples 0)
  have h2 := abs_lt.mp (samples 1)
  have h3 := abs_lt.mp (samples 2)
  have h4 := abs_lt.mp (samples 3)
  norm_num [cubicError] at h1 h2 h3 h4
  have zero : |e 0|<15*δ := by
    apply abs_lt.mpr; constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]
  have enlarge (j : Fin 4) := (samples j).trans (show δ<15*δ by linarith)
  intro j
  fin_cases j
  · simpa [cubicError] using zero
  · have H := enlarge 0
    norm_num at H ⊢
    exact H
  · have H := enlarge 1
    norm_num at H ⊢
    exact H
  · have H := enlarge 2
    norm_num at H ⊢
    exact H

end DoubleFlip
