import Mathlib.Analysis.Calculus.DerivativeTest
noncomputable section
namespace SE2Inverse
open Real Set Filter
open scoped Topology

/-- Curvature is needed only at stationary points to rule out an interior
maximum. A simultaneous local maximum and minimum would force a flat germ. -/
theorem fold_level_no_max {f : ℝ → ℝ} {x : ℝ} (cont : ContinuousAt f x)
    (curv : deriv f x=0 → 0<deriv (deriv f) x) : ¬IsLocalMax f x := by
  intro hi
  have pos := curv hi.deriv_eq_zero
  have lo := isLocalMin_of_deriv_deriv_pos pos hi.deriv_eq_zero cont
  have flat : f =ᶠ[𝓝 x] fun _ => f x :=
    (show ∀ᶠ z in 𝓝 x, f z≤f x from hi).and (show ∀ᶠ z in 𝓝 x, f x≤f z from lo)
      |>.mono (fun _ hz => le_antisymm hz.1 hz.2)
  have zero := flat.deriv.deriv_eq
  simp at zero
  linarith

/-- On every subinterval the open segment lies strictly below the larger
endpoint height. This does not require convexity away from stationary points. -/
theorem fold_level_between {f : ℝ → ℝ} {a b : ℝ} (co : ContinuousOn f (Icc a b))
    (curv : ∀ t∈Ioo a b, deriv f t=0 → 0<deriv (deriv f) t)
    {x y t : ℝ} (ax : a≤x) (yb : y≤b) (xt : x<t) (ty : t<y) :
    f t<max (f x) (f y) := by
  have forbid (z) (hz : z∈Ioo x y) : ¬IsLocalMax f z := by
    have mem : z∈Ioo a b := ⟨ax.trans_lt hz.1,hz.2.trans_le yb⟩
    exact fold_level_no_max ((co _ ⟨mem.1.le,mem.2.le⟩).continuousAt (Icc_mem_nhds mem.1 mem.2)) (curv z mem)
  have xy := xt.trans ty
  obtain ⟨z,hz,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr xy.le)
    (co.mono (Icc_subset_Icc ax yb))
  have cap : f z≤max (f x) (f y) := by
    rcases eq_or_lt_of_le hz.1 with eq|lt
    · rw [←eq];exact le_max_left _ _
    rcases eq_or_lt_of_le hz.2 with eq|gt
    · rw [eq];exact le_max_right _ _
    exact (forbid z ⟨lt,gt⟩ (top.isLocalMax (Icc_mem_nhds lt gt))).elim
  by_contra! h
  have other : IsMaxOn f (Icc x y) t := fun u hu => (top hu).trans (cap.trans h)
  exact forbid t ⟨xt,ty⟩ (other.isLocalMax (Icc_mem_nhds xt ty))

/-- The derivative cannot vanish at an interior point with a lower value
elsewhere on the segment. -/
theorem fold_level_regular {f : ℝ → ℝ} {a b x t : ℝ} (co : ContinuousOn f (Icc a b))
    (curv : ∀ z∈Ioo a b, deriv f z=0 → 0<deriv (deriv f) z)
    (hx : x∈Ioo a b) (ht : t∈Icc a b) (low : f t<f x) : deriv f x≠0 := by
  intro zero
  have localMin := isLocalMin_of_deriv_deriv_pos (curv x hx zero) zero
    ((co x ⟨hx.1.le,hx.2.le⟩).continuousAt (Icc_mem_nhds hx.1 hx.2))
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp (show {u | f x≤f u}∈𝓝 x from localMin)
  rcases lt_trichotomy t x with lt|eq|gt
  · obtain ⟨u,hu,ux⟩ := exists_between (max_lt lt (by linarith : x-ε<x))
    have tu := (le_max_left ..).trans_lt hu
    have near : u∈Metric.ball x ε := by rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr ux)]; linarith [(le_max_right t (x-ε)).trans_lt hu]
    have bound := fold_level_between co curv ht.1 hx.2.le tu ux
    rw [max_eq_right low.le] at bound
    exact bound.not_ge (ball near)
  · exact low.ne (congrArg f eq)
  · obtain ⟨u,xu,hu⟩ := exists_between (lt_min gt (by linarith : x<x+ε))
    have ut := hu.trans_le (min_le_left ..)
    have near : u∈Metric.ball x ε := by rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr xu)]; linarith [hu.trans_le (min_le_right t (x+ε))]
    have bound := fold_level_between co curv hx.1.le ht.2 xu ut
    rw [max_eq_left low.le] at bound
    exact bound.not_ge (ball near)
end SE2Inverse
