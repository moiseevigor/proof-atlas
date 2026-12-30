import SE2Conjugate.AngularRawBoundary
import SE2Conjugate.Midpoint

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set AmplitudeChart

/-- A forbidden one-sided interval of slopes forces both the actual
original-coordinate Jacobian determinant and the midpoint determinant to vanish. -/
theorem source_jacobian_of_forbidden {n : ℕ} {k ψ t R β w su sv sw : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (ht : 0<t) (hr : 0<R) (hw : 0<w) (u2 : su^2=1) (w2 : sw^2=1)
    (per : (core k hk.1 hk.2).periodCount t=n)
    (ray : (core k hk.1 hk.2).halfAngleTarget su ψ t=((su*(β*R),sv*R),sw*w))
    (forbidden : ∀ b<β, ¬rayHasPeriod n w b su sv sw) :
    (jacobian (rectifiedEndpoint su) ![t,k*ψ,k]).det=0 ∧
    (full k hk.1 hk.2).J2 (ψ+t/(2*k)) (t/(2*k))=0 := by
  let y : V3 := ![t,k*ψ,k]
  have phase : y 1/y 2=ψ := by change k*ψ/k=ψ;exact mul_div_cancel_left₀ ψ hk.1.ne'
  have raw : (core (y 2) hk.1 hk.2).halfAngleTarget su (y 1/y 2) (y 0)=((su*(β*R),sv*R),sw*w) := by
    rw [phase];exact ray
  have head : ((core (y 2) hk.1 hk.2).halfAngleTarget su (y 1/y 2) (y 0)).2≠0 := by
    rw [raw];exact mul_ne_zero (by intro h;simp [h] at w2) hw.ne'
  have absent (b : ℝ) (hb : b<β) : ((su*(b*R),sv*R),sw*w)∉periodImage ((core (y 2) hk.1 hk.2).periodCount (y 0)) su := by
    rintro ⟨l,hl,φ,T,pos,idx,target⟩
    exact forbidden b hb ⟨l,hl,φ,T,R,pos,hr,idx.trans per,target⟩
  have rank := raw_rank_of_missing (y:=y) hk ht head ((half_rectified_endpoint su y hk).trans raw) absent
  have zero : (jacobian (rectifiedEndpoint su) y).det=0 := by
    rw [jacobian_eq_linearMatrix,linearMatrix,LinearMap.det_toMatrix',LinearMap.det_eq_zero_iff_ker_ne_bot]
    exact fun ker => rank (LinearMap.ker_eq_bot_iff_range_eq_top.mp ker)
  refine ⟨zero,?_⟩
  have mid := (rectified_det_J2_zero_iff su u2 y hk.1 hk.2).mp zero
  rw [phase] at mid
  exact mid
end JacobiConcrete.HalfTurn
