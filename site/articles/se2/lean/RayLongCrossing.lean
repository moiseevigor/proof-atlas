import SE2Conjugate.MaxwellJoin

noncomputable section
namespace JacobiConcrete
open Set Real

/-- On the long seam the scalar in the cut test has the same sign as
the displacement from the transition radius, including at the join
with the Maxwell branch. No optimality assumption enters this comparison. -/
theorem ray_long_crossing (n : ℕ) {α m : ℝ} (ha : α ∈ Ioo 0 (π/2))
    (hm : m ∈ Ioo (sin α ^ 2) 1) :
    let s := sin α
    let R := Seam.longRadius n s m
    let C := maxwellTransitionRadius n α
    let b := 2*s*cos α / sqrt (m-s^2)
    (R < b ↔ R < C) ∧ (R = b ↔ R = C) ∧ (b < R ↔ C < R) := by
  intro s R C b
  let μ := maxwellTransition n α ^ 2
  obtain ⟨hμ, eqn, _⟩ := maxwell_long_equation n ha
  have hc : C = Seam.longRadius n s μ :=
    maxwell_threshold_long n ha (maxwell_transition_spec n ha).1 (maxwell_transition_spec n ha).2
  let f := fun x : ℝ => 2*s*cos α / sqrt (x-s^2)
  have meet : C = f μ := hc.trans eqn
  have sp : 0 < s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp := cos_pos_of_mem_Ioo (show α ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  have inc : StrictMonoOn (Seam.longRadius n s) (Ioo (s^2) 1) := by
    intro x hx y hy xy
    have root {t : ℝ} (ht : t ∈ Ioo (s^2) 1) : sqrt t ∈ Ioo s 1 := by
      exact ⟨(lt_sqrt sp.le).2 ht.1, by simpa using sqrt_lt_sqrt ((sq_nonneg s).trans ht.1.le) ht.2⟩
    simpa [Seam.longRadius, Seam.cellDrift, sq_sqrt ((sq_nonneg s).trans hx.1.le),
      sq_sqrt ((sq_nonneg s).trans hy.1.le)] using
      Seam.long_increasing sp n (root hx) (root hy) (sqrt_lt_sqrt ((sq_nonneg s).trans hx.1.le) xy)
  have dec : StrictAntiOn f (Ioo (s^2) 1) := by
    intro x hx y _ xy
    exact div_lt_div_of_pos_left (by positivity) (sqrt_pos.mpr (sub_pos.mpr hx.1))
      (sqrt_lt_sqrt (sub_nonneg.mpr hx.1.le) (sub_lt_sub_right xy _))
  rcases lt_trichotomy m μ with lt | eq | gt
  · have l : R < C := (inc hm hμ lt).trans_eq hc.symm
    have r : C < b := meet.trans_lt (dec hm hμ lt)
    simp [l, l.ne, l.not_gt, l.trans r, (l.trans r).ne, (l.trans r).not_gt]
  · have l : R = C := (congrArg (Seam.longRadius n s) eq).trans hc.symm
    have r : b = C := (congrArg f eq).trans meet.symm
    simp [l,r]
  · have l : C < R := hc.trans_lt (inc hμ hm gt)
    have r : b < C := (dec hμ hm gt).trans_eq meet.symm
    simp [l, l.ne', l.not_gt, r.trans l, (r.trans l).ne', (r.trans l).not_gt]

end JacobiConcrete
