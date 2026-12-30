import SE2Conjugate.ZeroHeadingReconstruction
import SE2Conjugate.RealCellRates

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

/-- The full endpoint in a cell, with both amplitudes free. -/
def fullCellChart (n : ℕ) (σ k A η : ℝ) : (ℝ×ℝ)×ℝ :=
  ((σ*(cellQ n k A*speed k η/speed k A),
    -σ*(-1)^n*cellV n k A*sin η),-k*(-1)^n*sin A*cos η/speed k A)

theorem full_cell_chart_endpoint {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (σ : ℝ)
    (n : ℕ) (A η : ℝ) :
    let J := core k hk.1 hk.2
    let p := complementaryTime k A n
    J.halfAngleTarget σ (firstIntegral k η-p) (2*k*p) = fullCellChart n σ k A η := by
  intro J p
  let q := cellQ n k A
  have pS := J.s_shift_n n (firstIntegral k A)
  have pC := J.c_shift_n n (firstIntegral k A)
  have pD := J.d_shift_n n (firstIntegral k A)
  change J.s p=(-1)^n*sin (amplitude k hk.1 hk.2 (firstIntegral k A)) at pS
  change J.c p=(-1)^n*cos (amplitude k hk.1 hk.2 (firstIntegral k A)) at pC
  change J.d p=speed k (amplitude k hk.1 hk.2 (firstIntegral k A)) at pD
  rw [amplitude_integral] at pS pC pD
  let τ := firstIntegral k η
  have S : J.s τ=sin η := congrArg sin (amplitude_integral k hk.1 hk.2 η)
  have C : J.c τ=cos η := congrArg cos (amplitude_integral k hk.1 hk.2 η)
  have D : J.d τ=speed k η := congrArg (speed k) (amplitude_integral k hk.1 hk.2 η)
  change J.halfAngleTarget σ (τ-p) (2*J.k*p)=_
  rw [J.half_angle_atlas]
  have Q : J.toJacobiFull.q p=q := complementary_drift hk A n
  have F : J.toJacobiFull.f1 p= -(J.c p*q)-J.d p*J.s p := by
    change J.c p*(J.eps p-p)-J.d p*J.s p=_
    change p-J.eps p=q at Q;rw [←Q];ring
  rw [Q,F,S,C,D,pS,pC,pD]
  rw [show J.k=k from rfl]
  dsimp only [fullCellChart,cellV,q]
  have dp := (speed_pos k hk.1 hk.2 A).ne'
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · dsimp only;field_simp [dp];ring
  · dsimp only;ring

end SE2Inverse.ZeroHeading
