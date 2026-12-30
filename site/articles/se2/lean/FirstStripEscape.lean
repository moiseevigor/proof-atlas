import SE2Conjugate.DisplacementBounds
import SE2Conjugate.HalfTurnSpectrum

noncomputable section
namespace JacobiCore

/-- After a half period the longitudinal displacement alone bounds the radius. -/
theorem half_period_radius_lower (J : JacobiCore) (σ ψ p : ℝ)
    (hs : σ^2=1) (hp : J.K ≤ p) :
    2*(J.K-J.E) ≤ J.radius σ ψ (2*J.k*p) := by
  let F := J.toJacobiFull
  have shift : F.terminalPhase ψ (2*J.k*J.K) = ψ + 2*J.K := by
    change ψ+(2*J.k*J.K)/J.k=_
    field_simp [J.k_pos.ne']
  have base : F.endpointW ψ (2*J.k*J.K)=2*(J.K-J.E) := by
    unfold JacobiFull.endpointW
    rw [shift]
    change (2*J.k*J.K)/J.k + J.eps ψ - J.eps (ψ+2*J.K) = _
    rw [J.eps_shift]; field_simp [J.k_pos.ne']; ring
  have monot := (J.endpointW_strict ψ).monotone (mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) J.k_pos.le))
  rw [← base]
  refine monot.trans ?_
  have h := J.radius_sq σ ψ (2*J.k*p) hs
  have nonneg : 0 ≤ J.radius σ ψ (2*J.k*p) := Real.sqrt_nonneg _
  exact (abs_le.mp (abs_le_of_sq_le_sq (by linarith only [h,sq_nonneg (J.transverse ψ (2*J.k*p))]) nonneg)).2
end JacobiCore

namespace JacobiConcrete
open Set Filter Topology
open scoped Topology

/-- A single modulus neighborhood works for every phase and every time on the strip. -/
theorem first_strip_escapes (M : ℝ) :
    ∀ᶠ k : ℝ in 𝓝[<] 1, ∀ (hk : k ∈ Ioo (0:ℝ) 1) (σ ψ p : ℝ), σ^2=1 →
      p ∈ Icc (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1 →
      M < (core k hk.1 hk.2).radius σ ψ (2*k*p) := by
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1/2:ℝ)<1),
    HalfTurn.radius_at_one.eventually_gt_atTop (max M 0)] with k near large
  intro hk σ ψ p hs hp
  let J := core k hk.1 hk.2
  have quarter := (J.toJacobiFull.pL_mem 0).1
  have bound : J.K ≤ p := by change J.toJacobiFull.K ≤ p; simpa using (le_trans quarter.le hp.1)
  have lower := J.half_period_radius_lower σ ψ p hs bound
  have h := (lt_div_iff₀ hk.1).mp (show max M 0 < (K k-HalfTurn.E k)/k from large)
  have ej : J.E = HalfTurn.E k := full_E k hk.1 hk.2
  rw [ej] at lower
  change 2*(K k - HalfTurn.E k) ≤ _ at lower
  have z := mul_nonneg (le_max_right M 0) (sub_nonneg.mpr near.1.le)
  change M < J.radius σ ψ (2*J.k*p)
  nlinarith only [h,lower,z,le_max_left M 0]
end JacobiConcrete
