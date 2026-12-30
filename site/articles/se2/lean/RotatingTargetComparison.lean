import SE2Conjugate.RotatingTargetBounds
import SE2Conjugate.RotatingBarrier

noncomputable section
namespace JacobiCore
open Real Set

theorem target_of_barrier_bound (G : (V w : ℝ) → 0<w → ℝ)
    (bound : ∀ {V r z h d D q : ℝ}, r∈Ioo (0:ℝ) 1 → z∈Icc (0:ℝ) 1 →
      ∀ (hh : 0<h) (hd : 0<d), 0≤q → h≤D → d^2=1-r^2 → z^2+h^2=1 →
      artanh r-r<q → |V|≤z*(r+q) → ∀ hw : 0<r*h/d, G V (r*h/d) hw < q*D/d) (J : JacobiCore) (σ ψ t : ℝ) (hs : σ^2=1) (ht : 0<t) :
    let T := J.halfAngleTarget σ ψ t
    ∀ hw : T.2≠0, G T.1.2 |T.2| (abs_pos.mpr hw) < |T.1.1| := by
  intro T hw
  let p := t/(2*J.k)
  let τ := ψ+p
  have hp : 0<p := div_pos ht (mul_pos (by norm_num) J.k_pos)
  have time : 2*J.k*p=t := by dsimp [p]; field_simp [J.k_pos.ne']
  have same : J.halfAngleTarget σ (τ-p) (2*J.k*p)=T := by simp [τ,time,T]
  have C := J.rotating_barrier_coordinates σ τ p hs hp
  dsimp only at C
  rw [same] at C
  obtain ⟨hr,hh,w,U,V⟩ := C hw
  have scalar := J.all_period_barrier_deficit hp
  have margin := bound hr ⟨abs_nonneg _,J.abs_s_le_one τ⟩ hh (J.d_pos p)
    (J.toJacobiFull.toJacobiInit.q_pos hp).le (J.cos_le_speed τ)
    (by simpa only [mul_pow,sq_abs] using J.sd p)
    (by simpa only [sq_abs,add_comm] using J.sc τ)
    (scalar.1.trans_lt scalar.2) V
  have strict := margin (div_pos (mul_pos hr.1 hh) (J.d_pos p))
  rw [U]
  have transport (a b : ℝ) (ha : 0<a) (hb : 0<b) (e : a=b) :
      G T.1.2 a ha=G T.1.2 b hb := by subst b; rfl
  rw [transport _ _ (abs_pos.mpr hw) _ w]
  exact strict
end JacobiCore
