import SE2Conjugate.RayCuspHeadingError

noncomputable section
namespace JacobiConcrete
open Real Set Filter Topology

/-- Both normalized series have the same first correction 3m/8 along the
physical branch. The constants depend only on the fixed period. -/
theorem ray_cusp_normalized_errors (n : ℕ) :
    let b := ((n+1:ℕ):ℝ)*π
    ∀ᶠ a in 𝓝[>] (0:ℝ),
      let k := maxwellTransition n a
      let m := k^2
      let h := 2*a/(b*k^3)
      let R := maxwellTransitionRadius n a
      m ≤ 1 ∧ h ∈ Icc (1/2:ℝ) 2 ∧
      |R/b-m-3*m^2/8| ≤ (256*b^2+6)*m^3 ∧
      |h-1-3*m/8| ≤ (266*b^2+6)*m^2 := by
  intro b
  have bp : 0 < b := by dsimp [b]; positivity
  have A := ray_cusp_normalized_heading_limit n
  have B := ray_cusp_normalized_radius_limit n
  have K := (ray_cusp_transition_limit n).pow 2
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<π/2 by positivity),
    A.eventually_lt_const (show b < 2*b by linarith),
    A.eventually_const_lt (show b/2 < b by linarith),
    B.eventually_lt_const (show b < 2*b by linarith),
    K.eventually_lt_const (show (0:ℝ)^2<1/2 by norm_num)] with a ha upper lower cap small
  let k := maxwellTransition n a
  let R := maxwellTransitionRadius n a
  have hk : k ∈ Ioo (0:ℝ) 1 := (maxwell_transition_spec n ha).1
  change (2*a)/k^3 < 2*b at upper
  change b/2 < (2*a)/k^3 at lower
  change R/k^2 < 2*b at cap
  change k^2 < 1/2 at small
  have kp := hk.1
  have up := (div_lt_iff₀ (pow_pos kp 3)).mp upper
  have lo := (lt_div_iff₀ (pow_pos kp 3)).mp lower
  have rc := (div_lt_iff₀ (sq_pos_of_pos kp)).mp cap
  have rp : 0 ≤ R := by change 0 ≤ 2*√(_); positivity
  have geom := ray_cusp_heading_error ha hk bp rp (by linarith : a ≤ b*k^3) rc.le (ray_cusp_heading_identity n ha)
  have re := ray_cusp_radius_moments n ha small.le
  change R-(b*k^2+3*b*(k^2)^2/8) ∈ Icc _ _ at re
  have ord : k^8 ≤ k^6 := by nlinarith [mul_nonneg (pow_nonneg kp.le 6) (show 0 ≤ 1-k^2 by linarith)]
  have rad : |R/b-k^2-3*(k^2)^2/8| ≤ (256*b^2+6)*(k^2)^3 := by
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_of_pos_left bp).mp
      field_simp [bp.ne']; nlinarith [re.1,mul_le_mul_of_nonneg_left ord (pow_nonneg bp.le 3),mul_nonneg bp.le (pow_nonneg kp.le 6)]
    · apply (mul_le_mul_iff_of_pos_left bp).mp
      field_simp [bp.ne']; nlinarith [re.2,mul_nonneg (pow_nonneg bp.le 3) (pow_nonneg kp.le 6)]
  refine ⟨by linarith,⟨(le_div_iff₀ (mul_pos bp (pow_pos kp 3))).2 (by linarith),
    (div_le_iff₀ (mul_pos bp (pow_pos kp 3))).2 (by linarith)⟩,rad,?_⟩
  have E := abs_le.mp rad
  have G := abs_le.mp geom
  have Bk : 0 < b*k^3 := by positivity
  have eq : (2*a/(b*k^3)-1-3*k^2/8)*(b*k^3) =
      (2*a-k*R)+b*k*(R/b-k^2-3*(k^2)^2/8) := by field_simp [bp.ne',kp.ne']; ring
  change |2*a/(b*k^3)-1-3*k^2/8| ≤ _
  rw [←mul_le_mul_iff_of_pos_right Bk,←abs_of_pos Bk,←abs_mul,abs_of_pos Bk,eq]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (mul_pos bp kp)]
  nlinarith [mul_le_mul_of_nonneg_left rad (mul_nonneg bp.le kp.le)]

end JacobiConcrete
