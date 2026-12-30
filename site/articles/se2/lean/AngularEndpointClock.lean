import SE2Conjugate.AngularInverseClock

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- An arbitrary signed rotating endpoint has the same clock and absolute
coordinates as its geometric target in lifted amplitude coordinates. -/
theorem angular_endpoint_clock {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (σ ψ t : ℝ) :
    let J := core k hk.1 hk.2
    let p := t/(2*k)
    let A := amplitude k hk.1 hk.2 p
    let B := amplitude k hk.1 hk.2 (ψ+p)
    let G := Umbilic.geometricTarget k A B
    J.periodCount t=⌊firstIntegral k A/(2*K k)⌋₊ ∧
    J.halfAngleTarget σ ψ t=((σ*G.1.1,σ*G.1.2),G.2) := by
  intro J p A B G
  have P : firstIntegral k A=p := integral_amplitude _ _ _ _
  have Q : firstIntegral k B=ψ+p := integral_amplitude _ _ _ _
  have clock : 2*J.k*p=t := mul_div_cancel₀ _ (mul_pos (by norm_num : (0:ℝ)<2) hk.1).ne'
  constructor
  · rw [P];change ⌊t/(4*(k*K k))⌋₊=⌊(t/(2*k))/(2*K k)⌋₊
    rw [div_div];congr 2;ring
  · have sign (v r : ℝ) : J.halfAngleTarget σ (v-r) (2*J.k*r)=
        let H := J.halfAngleTarget 1 (v-r) (2*J.k*r)
        ((σ*H.1.1,σ*H.1.2),H.2) := by simp only [J.half_angle_atlas,one_mul]
    dsimp only [G,Umbilic.geometricTarget];rw [dif_pos hk]
    simp only [P,Q,add_sub_cancel_right]
    rw [show 2*k*p=t from clock]
    simpa only [add_sub_cancel_right,clock] using sign (ψ+p) p

end JacobiConcrete.HalfTurn
