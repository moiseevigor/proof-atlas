import SE2Conjugate.FoldClockDirection
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- Scalar differentiated by the momentum certificate. -/
def foldMomentumPotential (m r w : ℝ) := (1-m)/(m*(1-r))+w^2/r

/-- The positive square root used by the interval calculation is precisely
the physical U-momentum coefficient after restoring its heading factor. -/
theorem fold_momentum_potential {k a w : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : sin a≠0)
    (hz : 0<sliceZ k a w) :
    let d := speed k a
    let z := sliceZ k a w
    let P := foldMomentumPotential (k^2) (k^2*sin a^2) w
    0<P ∧ 2*sqrt (1-k^2*z^2)/(k*d*(1+w^2))=2*sqrt P/(1+w^2) := by
  intro d z P
  have hd : 0<d := speed_pos k hk.1 hk.2 a
  have ds : d^2=1-k^2*sin a^2 := sq_sqrt (radicand_pos k hk.1 hk.2 a).le
  have zs : z^2=1-(w*d/(k*sin a))^2 := sq_sqrt (sqrt_pos.mp hz).le
  have gap : 0<1-k^2 := by nlinarith [hk.1,hk.2,mul_pos (sub_pos.mpr hk.2) (show 0<1+k by linarith [hk.1])]
  have pp : 0<P := by
    dsimp only [P,foldMomentumPotential];rw [←ds]
    exact add_pos_of_pos_of_nonneg (div_pos gap (mul_pos (sq_pos_of_pos hk.1) (sq_pos_of_pos hd))) (by positivity)
  have ratio : (1-k^2*z^2)/(k*d)^2=P := by
    dsimp only [P,foldMomentumPotential];rw [←ds,zs]
    field_simp [hk.1.ne',hd.ne',hs];ring
  have root := congrArg sqrt ratio
  rw [sqrt_div (by
    have := (div_pos_iff_of_pos_right (sq_pos_of_pos (mul_pos hk.1 hd))).mp (ratio.symm ▸ pp)
    exact this.le),sqrt_sq (mul_pos hk.1 hd).le] at root
  refine ⟨pp,?_⟩
  rw [←root];field_simp [hk.1.ne',hd.ne',show 1+w^2≠0 by positivity]
end JacobiConcrete.HalfTurn
