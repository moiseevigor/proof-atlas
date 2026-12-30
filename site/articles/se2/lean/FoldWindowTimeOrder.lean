import Mathlib.Analysis.Calculus.Deriv.MeanValue
noncomputable section
namespace SE2Inverse
open Set

/-- Along a fixed-|V| graph the two endpoint clocks are strictly ordered.
Subtracting the endpoint-zero boundary term from the clock makes its
derivative positive between the roots. -/
theorem fold_window_time_order {L R b v : ℝ} {T f ell : ℝ → ℝ}
    (ordered : L<R) (positive : 0<v) (left : f L=b) (right : f R=b)
    (below : ∀ z ∈ Ioo L R, f z<b)
    (ct : ContinuousOn T (Icc L R)) (cf : ContinuousOn f (Icc L R))
    (ce : ContinuousOn ell (Icc L R))
    (variation : ∀ z ∈ Ioo L R, HasDerivAt T (v*ell z*deriv f z) z)
    (smooth : ∀ z ∈ Ioo L R, DifferentiableAt ℝ f z)
    (momentum : ∀ z ∈ Ioo L R, DifferentiableAt ℝ ell z ∧ 0<deriv ell z) :
    T L<T R := by
  let G := fun z => T z + v*(b-f z)*ell z
  have mono : StrictMonoOn G (Icc L R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · exact ct.add ((continuousOn_const.mul (continuousOn_const.sub cf)).mul ce)
    · intro z hz
      rw [interior_Icc] at hz
      obtain ⟨de, pos⟩ := momentum z hz
      have h := (variation z hz).add (((((smooth z hz).hasDerivAt.const_sub b).const_mul v).mul de.hasDerivAt))
      change 0 < deriv (T + (fun y => v*(b-f y)) * ell) z
      rw [h.deriv]
      have hp := mul_pos (mul_pos positive (sub_pos.mpr (below z hz))) pos
      linarith only [hp]
  simpa [G,left,right] using mono (left_mem_Icc.mpr ordered.le) (right_mem_Icc.mpr ordered.le) ordered
end SE2Inverse
