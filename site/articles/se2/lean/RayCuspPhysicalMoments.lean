import SE2Conjugate.RayCuspAmplitude
import SE2Conjugate.RayCuspMoments
import SE2Conjugate.AmplitudeResidual

noncomputable section
namespace JacobiConcrete
open Real Set

/-- At the actual period-n Maxwell root the terminal gap is O(m). Hence
the two-moment expansion has explicit errors depending only on the period. -/
theorem ray_cusp_physical_moments (n : ℕ) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (small : k^2 ≤ 1/2) :
    let b := ((n+1:ℕ):ℝ)*π
    let A := maxwellAmplitude n k
    let δ := b-A
    let m := k^2
    let Q := firstIntegral k A-secondIntegral k A
    δ ≤ 4*b*m ∧ Q-(b*m/2+3*b*m^2/16) ∈ Icc (-128*b^3*m^4) (3*b*m^3) := by
  intro b A δ m Q
  obtain ⟨band,root⟩ := ray_cusp_amplitude_equation n hk
  change δ ∈ Ioo (0:ℝ) (π/2) at band
  change Q = speed k A*tan δ at root
  have hm : 0 ≤ m := sq_nonneg k
  have bp : 0 ≤ b := by dsimp [b]; positivity
  have eq := arc_density hk 0 A
  simp only [arcDisplacement,firstIntegral_zero,secondIntegral_zero,sub_zero] at eq
  have est := ray_cusp_truncated_moments (n+1) hm small band.1.le
  change (∫ t in (0:ℝ)..b-δ, m*sin t^2/√(1-m*sin t^2)) - _ ∈ Icc _ _ at est
  rw [show b-δ=A by dsimp [δ]; ring] at est
  change (∫ t in (0:ℝ)..A, k^2*sin t^2/speed k t) - _ ∈ Icc _ _ at est
  rw [←eq] at est
  change Q-(b*m/2+3*b*m^2/16) ∈ Icc (-(2*m*δ^3)) (3*b*m^3) at est
  have m2 : m*m ≤ m/2 := by nlinarith [mul_nonneg hm (show 0 ≤ 1/2-m by linarith)]
  have m3 : m^3 ≤ m/4 := by nlinarith [mul_le_mul_of_nonneg_left m2 hm]
  have upper : Q ≤ 2*b*m := by nlinarith [est.2,mul_le_mul_of_nonneg_left m2 bp,mul_le_mul_of_nonneg_left m3 bp,mul_nonneg bp hm]
  have sp := speed_pos k hk.1 hk.2 A
  have half : 1/2 ≤ speed k A := by
    nlinarith [speed_sq k A hk.1 hk.2,mul_le_mul_of_nonneg_left (sin_sq_le_one A) hm]
  have bound : δ ≤ 4*b*m := by
    have T := le_tan band.1.le band.2
    nlinarith [mul_le_mul_of_nonneg_left T sp.le,mul_nonneg (sub_nonneg.mpr half) band.1.le]
  refine ⟨bound,?_,est.2⟩
  nlinarith [est.1,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ band.1.le bound 3) hm]

end JacobiConcrete
