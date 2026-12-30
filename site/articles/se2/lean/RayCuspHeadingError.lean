import SE2Conjugate.RayCuspHeadingScale

noncomputable section
namespace JacobiConcrete
open Real Set Filter Topology

/-- On the cusp, replacing kR by the physical heading costs at most order
k⁷. The coefficient below is uniform in k once the two scale bounds hold. -/
theorem ray_cusp_heading_error {a k R b : ℝ} (ha : a ∈ Ioo (0:ℝ) (π/2))
    (hk : k ∈ Ioo (0:ℝ) 1) (bp : 0 < b) (rp : 0 ≤ R)
    (ac : a ≤ b*k^3) (rc : R ≤ 2*b*k^2)
    (id : sin a * √(R^2+4*cos a^2) = k*R) :
    |2*a-k*R| ≤ 10*b^3*k^7 := by
  have kp := hk.1
  let d := √(R^2+4*cos a^2)
  have dp : 0 ≤ d := sqrt_nonneg _
  have s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sa := sin_le ha.1.le
  have rad : d^2 = R^2+4*cos a^2 := sq_sqrt (by positivity)
  have sb : a ≤ b*k^2 := ac.trans (by nlinarith [mul_nonneg (mul_nonneg bp.le (sq_nonneg k)) (sub_nonneg.mpr hk.2.le)])
  have aa := pow_le_pow_left₀ ha.1.le sb 2
  have rs := pow_le_pow_left₀ rp rc 2
  have ss := pow_le_pow_left₀ s.le sa 2
  have dd : |d-2| ≤ 8*b^2*k^4 := by
    have e : d^2-4 = R^2-4*sin a^2 := by linarith [sin_sq_add_cos_sq a]
    have prod : |d-2| * (d+2) ≤ 8*b^2*k^4 := by
      rw [←abs_of_nonneg (show 0 ≤ d+2 by positivity),←abs_mul,show (d-2)*(d+2)=d^2-4 by ring,e]
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg R,sq_nonneg (sin a),sq_nonneg (b*k^2)]
    nlinarith [mul_nonneg (abs_nonneg (d-2)) dp,abs_nonneg (d-2)]
  have ds := mul_le_mul (sa.trans ac) dd (abs_nonneg _) (by positivity : 0 ≤ b*k^3)
  have cub := mul_le_mul ac aa (sq_nonneg a) (by positivity : 0 ≤ b*k^3)
  have dist : |a-sin a| ≤ a^3/6 := by rw [abs_of_nonneg (sub_nonneg.mpr sa)]; linarith [sin_ge_sub_cube ha.1.le]
  change sin a*d=k*R at id
  rw [←id,show 2*a-sin a*d=2*(a-sin a)+sin a*(2-d) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos s,abs_sub_comm 2 d,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [pow_nonneg hk.1.le 7,mul_nonneg (pow_nonneg bp.le 3) (pow_nonneg hk.1.le 7)]

end JacobiConcrete
