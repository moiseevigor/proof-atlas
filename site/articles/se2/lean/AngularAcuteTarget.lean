import SE2Conjugate.AngularSourceClock
import SE2Conjugate.UmbilicGeometry
import SE2Conjugate.PairSourceOrder

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- Absolute endpoint components after removing the completed half-turns. -/
theorem angular_acute_target {k A a : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) (π/2))
    (n : ℕ) (clock : firstIntegral k a+2*(n:ℝ)*K k=firstIntegral k A) (B : ℝ) :
    let G := Umbilic.geometricTarget k A B
    let q := periodDrift n k a
    let d := speed k a
    (|G.1.1|,|G.1.2|,|G.2|) =
      (q*speed k B/d,k*abs (sin B)*(cos a*q+d*sin a)/d,k*sin a*abs (cos B)/d) := by
  intro G q d
  obtain ⟨_,_,amp,drift⟩ := angular_source_clock hk ha n
  rw [clock,amplitude_integral] at amp
  rw [clock] at drift
  have qA : firstIntegral k A-secondIntegral k A=q := by simpa only [epsilon,amplitude_integral,q,periodDrift,arcDrift,K] using drift
  let j := (-1:ℝ)^n
  have ja : |j|=1 := by simp [j,abs_pow]
  have j2 : j^2=1 := by rw [←sq_abs,ja];norm_num
  have sA : sin A=j*sin a := by rw [amp,sin_add_nat_mul_pi]
  have cA : cos A=j*cos a := by rw [amp,cos_add_nat_mul_pi]
  have dA : speed k A=d := by simp only [d,speed,sA,mul_pow,j2,one_mul]
  have sa := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have ca := cos_pos_of_mem_Ioo (show a∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  have dp : 0<d := speed_pos k hk.1 hk.2 a
  have gap : 0<arcDrift k (π/2) := sub_pos.mpr (by simpa only [full_K,full_E,K] using (full k hk.1 hk.2).E_lt_K)
  have base : 0≤arcDrift k a := by simpa [arcDrift,firstIntegral_zero,secondIntegral_zero] using arc_drift_angle_mono hk ha.1.le
  have qp : 0≤q := add_nonneg (mul_nonneg (by positivity) gap.le) base
  have coeff : 0<cos a*q+d*sin a := add_pos_of_nonneg_of_pos (mul_nonneg ca.le qp) (mul_pos dp sa)
  dsimp only [G];rw [Umbilic.geometric_target_components hk,qA,sA,cA,dA]
  rw [show -(j*cos a*q)-d*(j*sin a)= -j*(cos a*q+d*sin a) by ring]
  simp only [abs_div,abs_mul,abs_neg,ja,abs_of_pos hk.1,abs_of_pos dp,
    abs_of_pos (speed_pos k hk.1 hk.2 B),abs_of_nonneg qp,abs_of_pos sa,abs_of_pos coeff,one_mul]
  ring_nf

end JacobiConcrete.HalfTurn
