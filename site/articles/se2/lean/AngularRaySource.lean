import SE2Conjugate.AngularSignedSource
import SE2Conjugate.AngularSliceRange

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- At or above the variational threshold each choice of coordinate
signs is realized at some positive radius with the specified actual period. -/
theorem angular_ray_source {n : ℕ} (hn : 0<n) {w b su sv sw : ℝ} (hw : 0<w)
    (level : angularThreshold n w≤b) (u2 : su^2=1) (v2 : sv^2=1) (w2 : sw^2=1) :
    ∃ k : ℝ, ∃ hk : k∈Ioo (0:ℝ) 1, ∃ ψ t R : ℝ, 0<t ∧ 0<R ∧
      (core k hk.1 hk.2).periodCount t=n ∧
      (core k hk.1 hk.2).halfAngleTarget su ψ t=((su*(b*R),sv*R),sw*w) := by
  obtain ⟨p,hp,H⟩ := (angular_exact_range hn hw).symm ▸ (show b∈Ici (angularThreshold n w) from level)
  let k := sqrt p.1
  let A := p.2
  obtain ⟨hk,ha,dom⟩ := angular_domain_bounds hw hp
  let d := speed k A
  let h := w*d/(k*sin A)
  let z := sliceZ k A w
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have dp : 0<d := speed_pos k hk.1 hk.2 A
  have zp : 0<z := (angular_denominator_bound hk ha hw dom).1
  have zsq : z^2=1-h^2 := sq_sqrt (sqrt_pos.mp zp).le
  have hd : k*sin A*h=w*d := mul_div_cancel₀ _ (mul_pos hk.1 sp).ne'
  obtain ⟨ψ,t,time,per,target⟩ := angular_signed_source hk ha n u2 v2 w2 (show z^2+h^2=1 by linarith only [zsq]) hd
  let den := slopeDen n k A w
  have denp : 0<den := (angular_residual_identity (b:=b) hw hp n).1
  let R := den/d
  refine ⟨k,hk,ψ,t,R,time,div_pos denp dp,per,?_⟩
  have eqn : periodDrift n k A*sqrt (1-k^2*z^2)=b*den := (div_eq_iff denp.ne').mp
    (by rw [mul_comm (periodDrift n k A) _];exact H)
  change _=((su*((periodDrift n k A*sqrt (1-k^2*z^2))/d),sv*R),sw*w) at target
  rw [target,eqn];dsimp only [R];ring_nf
end JacobiConcrete.HalfTurn
