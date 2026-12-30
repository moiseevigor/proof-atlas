import SE2Conjugate.AngularSliceResidual
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- At fixed heading the drift direction in (U,V) has constant squared norm.
The last term in V has a square independent of both elliptic integrals. -/
theorem fold_clock_direction {k a w : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : sin a≠0)
    (hz : 0<sliceZ k a w) :
    let d := speed k a
    let z := sliceZ k a w
    let D := sqrt (1-k^2*z^2)
    (D/d)^2+(k*z*cos a/d)^2=1+w^2 ∧
      (k*z*sin a)^2=(1+w^2)*k^2*sin a^2-w^2 := by
  intro d z D
  have hd : 0<d := speed_pos k hk.1 hk.2 a
  have ds : d^2=1-k^2*sin a^2 := sq_sqrt (radicand_pos k hk.1 hk.2 a).le
  have zs : z^2=1-(w*d/(k*sin a))^2 := sq_sqrt (sqrt_pos.mp hz).le
  have zle : z^2≤1 := by rw [zs]; linarith [sq_nonneg (w*d/(k*sin a))]
  have pos : 0<1-k^2*z^2 := by
    have := mul_le_mul_of_nonneg_left zle (sq_nonneg k)
    nlinarith [hk.1,hk.2,mul_pos (sub_pos.mpr hk.2) (show 0<1+k by linarith [hk.1])]
  have Ds : D^2=1-k^2*z^2 := sq_sqrt pos.le
  have circ := sin_sq_add_cos_sq a
  have ps : (k*z*sin a)^2=(1+w^2)*k^2*sin a^2-w^2 := by
    simp only [mul_pow,zs,div_pow]; field_simp [hk.1.ne',hs]
    rw [ds];ring
  refine ⟨?_,ps⟩
  rw [div_pow,div_pow,←add_div,div_eq_iff (pow_ne_zero 2 hd.ne'),Ds]
  linear_combination k^2*z^2*circ - ps - (1+w^2)*ds
end JacobiConcrete.HalfTurn
