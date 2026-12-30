import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
namespace SE2Inverse
open Real Filter
open scoped Topology

/-- Differentiate the two squared identities before taking the component of
the target velocity along its constant-length drift direction. -/
theorem fold_clock_projection {A B P q : ℝ → ℝ} {a c k d w : ℝ}
    (da : DifferentiableAt ℝ A a) (db : DifferentiableAt ℝ B a)
    (dp : DifferentiableAt ℝ P a) (dq : HasDerivAt q (1/d-d) a)
    (norm : ∀ᶠ x in 𝓝 a, A x^2+B x^2=c)
    (offset : ∀ᶠ x in 𝓝 a, P x^2=c*k^2*sin x^2-w^2)
    (link : B a*(d*sin a)=P a*cos a) (hs : sin a≠0) (hd : d≠0)
    (speed : d^2=1-k^2*sin a^2) :
    A a*deriv (fun x => q x*A x) a + B a*deriv (fun x => q x*B x+P x) a =
      c*k^2/d := by
  have n := ((da.hasDerivAt.pow 2).add (db.hasDerivAt.pow 2)).unique
    ((hasDerivAt_const a c).congr_of_eventuallyEq norm)
  have p := (dp.hasDerivAt.pow 2).unique
    (((((hasDerivAt_sin a).pow 2).const_mul (c*k^2)).sub_const (w^2)).congr_of_eventuallyEq offset)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at n p
  have nt : A a*deriv A a+B a*deriv B a=0 := by linarith only [n]
  have pt : P a*deriv P a=c*k^2*sin a*cos a := by linarith only [p]
  have bp : B a*deriv P a*d=c*k^2*cos a^2 := by
    apply mul_right_cancel₀ hs
    linear_combination deriv P a*link + cos a*pt
  change A a*deriv (q*A) a + B a*deriv (q*B+P) a = _
  rw [(dq.mul da.hasDerivAt).deriv,((dq.mul db.hasDerivAt).add dp.hasDerivAt).deriv]
  field_simp [hd]
  linear_combination (1-d^2)*norm.self_of_nhds + d*q a*nt + bp - c*speed + c*k^2*(sin_sq_add_cos_sq a)
end SE2Inverse
