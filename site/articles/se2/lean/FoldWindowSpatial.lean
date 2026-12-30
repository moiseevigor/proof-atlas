import SE2Conjugate.FoldWindowMomentum
import SE2Conjugate.HalfAngleAtlas
noncomputable section
namespace JacobiCore
open Real Addition

/-- Spatial momenta at the actual starting phase expressed in the midpoint
chart. At period one c(p)=-cos(alpha), giving the sign in the V coefficient. -/
theorem midpoint_spatial_momenta (J : JacobiCore) (τ p : ℝ) :
    let w := -J.k*J.s p*J.c τ/J.d p
    let H := J.d p^2*(1+w^2)
    J.s (τ-p)=(J.s τ*J.c p*J.d p-J.s p*J.c τ*J.d τ)/H ∧
      -J.d (τ-p)/J.k= -(J.d τ*J.d p+J.k^2*J.s τ*J.s p*J.c τ*J.c p)/(J.k*H) := by
  intro w H
  have hd := (J.d_pos p).ne'
  have den : H=1-J.k^2*J.s τ^2*J.s p^2 := by
    dsimp [H,w]
    rw [div_pow,mul_add,mul_one,mul_div_cancel₀ _ (pow_ne_zero 2 hd)]
    linear_combination J.sd p + (J.k^2*J.s p^2)*(J.sc τ)
  obtain ⟨s0,_,d0⟩ := addition J τ (-p)
  simp only [← sub_eq_add_neg,addS,addD,numS,numD,delta,
    J.s_neg,(even_cd J p).1,(even_cd J p).2,neg_sq] at s0 d0
  rw [den,s0,d0]
  constructor
  · ring
  · rw [div_mul_eq_div_div]
    ring

/-- The rectified covector at any rotating source acts directly on a
fixed-heading tangent. This identity also holds on the singular locus. -/
theorem midpoint_rectified_covector (J : JacobiCore) (τ p u v : ℝ) :
    let w := -J.k*J.s p*J.c τ/J.d p
    J.s (τ-p)*(2*(w*u-v)/(1+w^2))+(-J.d (τ-p)/J.k)*(-2*(u+w*v)/(1+w^2)) =
      (2*J.d τ/(J.k*J.d p*(1+w^2)))*u-(2*J.s τ*J.c p/(J.d p*(1+w^2)))*v := by
  intro w
  have heading : J.k*(-J.s p)*J.c τ=w*J.d p := by
    dsimp [w]; rw [div_mul_cancel₀ _ (J.d_pos p).ne']; ring
  obtain ⟨px,py⟩ := J.midpoint_spatial_momenta τ p
  rw [px,py]
  have eval := SE2Inverse.fold_momentum_pullback (C := -J.c p) (D := J.d τ)
    (z := J.s τ) J.k_pos.ne' (J.d_pos p).ne' heading u v
  dsimp only at eval
  simpa only [w,mul_neg,neg_mul,neg_neg,sub_eq_add_neg,neg_div] using eval
end JacobiCore
