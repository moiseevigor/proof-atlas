import SE2Conjugate.AngularRayCoordinates
import SE2Conjugate.AngularAcuteTarget
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder
/-- Reduce an actual positive-time source on an exterior ray to a single
acute amplitude and its three absolute endpoint equations. -/
theorem angular_exterior_reduction {n : ℕ} {k ψ t R b w su sv sw : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (ht : 0<t) (hr : 0<R) (hw : 0<w) (exterior : b<w) (u2 : su^2=1) (v2 : sv^2=1) (w2 : sw^2=1)
    (per : (core k hk.1 hk.2).periodCount t=n)
    (ray : (core k hk.1 hk.2).halfAngleTarget su ψ t=((su*(b*R),sv*R),sw*w)) :
    ∃ a B : ℝ, a∈Ioo (0:ℝ) (π/2) ∧
      (b*R,R,w)=(periodDrift n k a*speed k B/speed k a,
       k*abs (sin B)*(cos a*periodDrift n k a+speed k a*sin a)/speed k a,
       k*sin a*abs (cos B)/speed k a) := by
  obtain ⟨A,B,hp,idx,hb,vr,wz,slope⟩ := angular_ray_coordinates hk ht hr hw u2 v2 w2 ray
  obtain ⟨a,⟨ha,clock⟩,_⟩ := exterior_acute_clock hk hp.le (slope ▸ hb) (slope ▸ wz ▸ exterior)
  rw [←idx,per] at clock
  have coord := angular_acute_target hk ha n clock B
  simp only [vr,wz] at coord
  rw [vr] at slope
  rw [(div_eq_iff hr.ne').mp slope] at coord
  exact ⟨a,B,ha,coord⟩
end JacobiConcrete.HalfTurn
