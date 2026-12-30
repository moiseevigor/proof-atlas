import SE2Conjugate.AngularEndpointClock
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- A signed physical ray at positive time and scale gives the unsigned
geometric slope, its strict positivity, and its actual period index. -/
theorem angular_ray_coordinates {k ψ t R b w su sv sw : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (ht : 0<t) (hr : 0<R) (hw : 0<w) (u2 : su^2=1) (v2 : sv^2=1) (w2 : sw^2=1)
    (ray : (core k hk.1 hk.2).halfAngleTarget su ψ t=((su*(b*R),sv*R),sw*w)) :
    ∃ A B : ℝ, let G := Umbilic.geometricTarget k A B
               0<firstIntegral k A ∧ (core k hk.1 hk.2).periodCount t=⌊firstIntegral k A/(2*K k)⌋₊ ∧
               0<b ∧ |G.1.2|=R ∧ |G.2|=w ∧ |G.1.1| / |G.1.2|=b := by
  let J := core k hk.1 hk.2
  let p := t/(2*k)
  let A := amplitude k hk.1 hk.2 p
  let B := amplitude k hk.1 hk.2 (ψ+p)
  let G := Umbilic.geometricTarget k A B
  obtain ⟨period,coords⟩ := angular_endpoint_clock hk su ψ t
  change J.halfAngleTarget su ψ t=((su*G.1.1,su*G.1.2),G.2) at coords
  have eqn := coords.symm.trans ray
  obtain ⟨xy,z⟩ := Prod.mk.inj eqn
  obtain ⟨x,y⟩ := Prod.mk.inj xy
  have pp : 0<p := div_pos ht (mul_pos (by norm_num) hk.1)
  have P : firstIntegral k A=p := integral_amplitude _ _ _ _
  have qpos := J.toJacobiFull.q_pos pp
  change 0<p-epsilon k hk.1 hk.2 p at qpos
  have U : 0<G.1.1 := by
    dsimp only [G];rw [Umbilic.geometric_target_components hk]
    exact div_pos (mul_pos (by simpa only [P,epsilon] using qpos) (speed_pos k hk.1 hk.2 B)) (speed_pos k hk.1 hk.2 A)
  have unit {s : ℝ} (h : s^2=1) : |s|=1 := by rw [←sqrt_sq_eq_abs,h,sqrt_one]
  have ux := mul_left_cancel₀ (show su≠0 by intro h;simp [h] at u2) x
  have vy := congrArg abs y
  simp only [abs_mul,unit u2,unit v2,one_mul,abs_of_pos hr] at vy
  have wz := congrArg abs z
  simp only [abs_mul,unit w2,one_mul,abs_of_pos hw] at wz
  refine ⟨A,B,P ▸ pp,period,pos_of_mul_pos_left (ux ▸ U) hr.le,vy,wz,?_⟩
  rw [abs_of_pos U,ux,vy,mul_div_cancel_right₀ _ hr.ne']
end JacobiConcrete.HalfTurn
