import SE2Conjugate.ZeroCellJacobian
import SE2Conjugate.ZeroSeamOrientation
import SE2Conjugate.OscillatingHamiltonian

noncomputable section
namespace JacobiConcrete.Winding
open Real Set AmplitudeChart

/-- At every positive half-time in the finite-heading chart, the two
nonsingular Jacobians are evaluated at the same source; the target is
computed from the actual Cartesian Hamiltonian flow. -/
theorem oscillating_flow_chart_regular {k σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (sg : σ^2=1)
    (τ p : ℝ) (hp : 0<p) (finite : cn k hk.1 hk.2 p≠0) :
    let a := amplitude k hk.1 hk.2
    let z : V3 := ![a p,a τ,k]
    let f := oscillatingFlow hk σ (τ-p) (2*p)
    let w := tan (f 2/2)
    oscillatingSourceChart z=![τ-p,2*p,k] ∧
    oscillatingAmplitudeChart σ z=![-(f 1-f 0*w)/2,-(f 0+f 1*w)/2,w] ∧
    (jacobian oscillatingSourceChart z).det≠0 ∧ (jacobian (oscillatingAmplitudeChart σ) z).det<0 := by
  intro a z f w
  have ap := amplitude_strictMono k hk.1 hk.2 hp
  rw [amplitude_zero] at ap
  have p0 : first 0 z=p := integral_amplitude ..
  have p1 : first 1 z=τ := integral_amplitude ..
  refine ⟨?_,?_,(oscillating_source_jacobian z hk).2,oscillating_all_cells_jacobian_neg σ k _ _ hk ap finite sg⟩
  · unfold oscillatingSourceChart
    rw [p0,p1];rfl
  · have H := oscillating_amplitude_endpoint σ z hk
    dsimp only at H
    rw [p0,p1] at H
    have eq := H.symm.trans (oscillating_flow_target hk sg τ p finite).symm
    ext i;fin_cases i
    · exact congrArg Prod.fst eq
    · exact congrArg (fun y : ℝ×ℝ×ℝ => y.2.1) eq
    · exact congrArg (fun y : ℝ×ℝ×ℝ => y.2.2) eq

/-- Every normalized seam source in cell zero has strictly negative
endpoint determinant and nonsingular source coordinates. -/
theorem zero_seam_endpoint_regular {V W : ℝ} {s : ℝ×ℝ×ℝ×ℝ} (hit : zeroSeamSource V W s) :
    ∃ hk : s.2.1∈Ioo (0:ℝ) 1,
      let a := amplitude s.2.1 hk.1 hk.2
      let z : V3 := ![a s.2.2.2,a s.2.2.1,s.2.1]
      oscillatingAmplitudeChart s.1 z=![0,V,W] ∧
      (jacobian oscillatingSourceChart z).det≠0 ∧ (jacobian (oscillatingAmplitudeChart s.1) z).det<0 := by
  rcases s with ⟨σ,k,τ,p⟩
  obtain ⟨sg,hk,_,hp,small,target⟩ := hit
  change 0<p at hp
  change p<K k at small
  have order := firstIntegral_strictMono k hk.1 hk.2
  have angle : amplitude k hk.1 hk.2 p<π/2 :=
    order.lt_iff_lt.mp (by rw [integral_amplitude]; exact small)
  have ap := amplitude_strictMono k hk.1 hk.2 hp
  rw [amplitude_zero] at ap
  have cnz : cn k hk.1 hk.2 p≠0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],angle⟩).ne'
  have r := oscillating_flow_chart_regular hk sg τ p hp cnz
  refine ⟨hk,?_,r.2.2⟩
  have eq := (oscillating_flow_target hk sg τ p cnz).trans target
  rw [r.2.1]
  ext i;fin_cases i
  · exact congrArg Prod.fst eq
  · exact congrArg (fun y : ℝ×ℝ×ℝ => y.2.1) eq
  · exact congrArg (fun y : ℝ×ℝ×ℝ => y.2.2) eq

end JacobiConcrete.Winding
