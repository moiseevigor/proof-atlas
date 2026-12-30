import SE2Conjugate.FoldClockProjection
noncomputable section
namespace SE2Inverse
open Real Filter
open scoped Topology

/-- At fixed amplitude the squared offset is quadratic in the modulus.
Projecting kills the moving drift direction and leaves one boundary term. -/
theorem fold_clock_modulus_projection {A B P q : ℝ → ℝ} {a c k d w r : ℝ}
    (da : DifferentiableAt ℝ A k) (db : DifferentiableAt ℝ B k)
    (dp : DifferentiableAt ℝ P k) (dq : HasDerivAt q r k)
    (norm : ∀ᶠ x in 𝓝 k, A x^2+B x^2=c)
    (offset : ∀ᶠ x in 𝓝 k, P x^2=c*x^2*sin a^2-w^2)
    (link : B k*(d*sin a)=P k*cos a) (hs : sin a≠0) (hd : d≠0) :
    A k*deriv (fun x => q x*A x) k + B k*deriv (fun x => q x*B x+P x) k =
      c*(r+k*(sin a*cos a/d)) := by
  have n := ((da.hasDerivAt.pow 2).add (db.hasDerivAt.pow 2)).unique
    ((hasDerivAt_const k c).congr_of_eventuallyEq norm)
  have p := (dp.hasDerivAt.pow 2).unique
    ((((((hasDerivAt_id' k).pow 2).const_mul c).mul_const (sin a^2)).sub_const (w^2)).congr_of_eventuallyEq offset)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at n p
  have nt : A k*deriv A k+B k*deriv B k=0 := by linarith only [n]
  have pt : P k*deriv P k=c*k*sin a^2 := by linarith only [p]
  have bp : B k*deriv P k*d=c*k*sin a*cos a := by
    apply mul_right_cancel₀ hs
    linear_combination deriv P k*link + cos a*pt
  change A k*deriv (q*A) k + B k*deriv (q*B+P) k = _
  rw [(dq.mul da.hasDerivAt).deriv,((dq.mul db.hasDerivAt).add dp.hasDerivAt).deriv]
  field_simp [hd]
  linear_combination d*r*norm.self_of_nhds + d*q k*nt + bp
end SE2Inverse
