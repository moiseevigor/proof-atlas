import SE2Conjugate.MaxwellBranch
import SE2Conjugate.WindingReconstruction

noncomputable section
namespace JacobiConcrete
open Real Set

/-- The selected Maxwell root has a terminal gap strictly inside the last
quarter turn. Its elliptic drift equals the speed times the tangent of that gap. -/
theorem ray_cusp_amplitude_equation (n : ℕ) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    let A := maxwellAmplitude n k
    let δ := ((n+1:ℕ):ℝ)*π-A
    δ ∈ Ioo (0:ℝ) (π/2) ∧ firstIntegral k A-secondIntegral k A = speed k A*tan δ := by
  intro A δ
  let J := (full k hk.1 hk.2).toJacobiPeriodic
  let p := J.pM n
  have ha : A = amplitude k hk.1 hk.2 p := dif_pos hk
  obtain ⟨band,zero⟩ := J.pM_spec n
  change (2*(n:ℝ)+1)*K k < p ∧ p < (2*(n:ℝ)+2)*K k at band
  have mono := amplitude_strictMono k hk.1 hk.2
  have lo := mono (show K k+2*n*K k < p by linarith [band.1])
  have hi := mono (show p < 0+2*(n+1:ℕ)*K k by push_cast; linarith [band.2])
  rw [Winding.amplitude_half_turns hk,show amplitude k hk.1 hk.2 (K k)=π/2 from amplitude_integral ..,←ha] at lo
  rw [Winding.amplitude_half_turns hk,amplitude_zero,zero_add,←ha] at hi
  have gap : δ ∈ Ioo (0:ℝ) (π/2) := by dsimp [δ]; push_cast at *; constructor <;> linarith
  refine ⟨gap,?_⟩
  have hc : cos A ≠ 0 := by
    rw [ha]; exact J.c_ne_on_I n ⟨(J.pM_spec n).1.1,by nlinarith [(J.pM_spec n).1.2,J.K_pos]⟩
  change cos (amplitude k hk.1 hk.2 p)*(secondIntegral k (amplitude k hk.1 hk.2 p)-p)-
    speed k (amplitude k hk.1 hk.2 p)*sin (amplitude k hk.1 hk.2 p)=0 at zero
  have time : firstIntegral k A=p := ha ▸ integral_amplitude ..
  rw [←ha,←time] at zero
  rw [show tan δ = -tan A from tan_nat_mul_pi_sub A (n+1),tan_eq_sin_div_cos]
  field_simp [hc]
  linarith only [zero]

end JacobiConcrete
