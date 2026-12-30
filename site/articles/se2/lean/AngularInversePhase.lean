import SE2Conjugate.AngularSliceResidual

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- Recover the admissible angular point and its transverse phase factor
from the absolute heading of an acute source with nonzero transverse sine. -/
theorem angular_inverse_phase {k a B w : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (ha : a∈Ioo (0:ℝ) (π/2)) (sb : sin B ≠ 0)
    (heading : w*speed k a=k*sin a*|cos B|) :
    (k^2,a)∈angularDomain w ∧ sliceZ k a w=|sin B| := by
  let t := k*sin a
  have sa := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have tp : 0<t := mul_pos hk.1 sa
  have hc : w*speed k a/t=|cos B| := (div_eq_iff tp.ne').mpr (by simpa [t,mul_comm] using heading)
  have circ := sin_sq_add_cos_sq B
  have zs : sliceZ k a w=|sin B| := by
    change sqrt (1-(w*speed k a/t)^2)=_
    rw [hc,sq_abs,show 1-cos B^2=sin B^2 by linarith only [circ],sqrt_sq_eq_abs]
  have spd : speed k a^2=1-t^2 := by
    dsimp only [t];rw [mul_pow];exact sq_sqrt (radicand_pos k hk.1 hk.2 a).le
  have hs := congrArg (fun x : ℝ => x^2) heading
  change (w*speed k a)^2=(t*|cos B|)^2 at hs
  rw [mul_pow,mul_pow,spd,sq_abs] at hs
  have strict := mul_lt_mul_of_pos_left (show cos B^2<1 by linarith [sq_pos_of_ne_zero sb]) (sq_pos_of_pos tp)
  have gap : w^2/(1+w^2)<t^2 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [strict,hs])
  dsimp only [t] at gap
  rw [mul_pow] at gap
  have kp := sq_pos_of_pos hk.1
  have floor := gap.trans_le (mul_le_of_le_one_right kp.le (sin_sq_le_one a))
  have sq : (w^2/(1+w^2))/k^2 < sin a^2 := (div_lt_iff₀ kp).mpr (by simpa only [mul_comm] using gap)
  have angle : arcsin (sqrt ((w^2/(1+w^2))/k^2))<a := (arcsin_lt_iff_lt_sin' (show a∈Ioc (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2.le⟩)).mpr
    ((sqrt_lt' sa).mpr sq)
  exact ⟨⟨floor,by nlinarith [hk.1,hk.2,mul_pos (sub_pos.mpr hk.2) (by linarith [hk.1] : 0<1+k)],angle,ha.2⟩,zs⟩

end JacobiConcrete.HalfTurn
