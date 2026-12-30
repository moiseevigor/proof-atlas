import SE2Conjugate.AngularSublevelEdge
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- The squared slack in the domain inequality is exactly proportional to z². -/
theorem angular_heading_slack {k A w : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ha : A∈Ioo (0:ℝ) (π/2))
    (hw : 0<w) (dom : w^2/(1+w^2)<(k*sin A)^2) :
    let z := sqrt (1-(w*speed k A/(k*sin A))^2)
    (1+w^2)*((k*sin A)^2-w^2/(1+w^2))=(k*sin A)^2*z^2 := by
  intro z
  have sa := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have t := mul_pos hk.1 sa
  have h := (div_lt_iff₀ (by positivity : 0<1+w^2)).mp dom
  have ds : speed k A^2=1-(k*sin A)^2 := by rw [mul_pow];exact sq_sqrt (radicand_pos k hk.1 hk.2 A).le
  have rad : 0<1-(w*speed k A/(k*sin A))^2 := by
    rw [div_pow,mul_pow,sub_pos,div_lt_one (sq_pos_of_pos t),ds];nlinarith only [h]
  rw [show z^2=1-(w*speed k A/(k*sin A))^2 from sq_sqrt rad.le,div_pow,mul_pow w,ds]
  field_simp [hk.1.ne',sa.ne',t.ne',show (1+w^2)≠0 by positivity]
  <;> ring

/-- A fixed positive margin separates the whole sublevel from both the
lower angular boundary and the heading modulus floor. -/
theorem angular_sublevel_margin {w c M : ℝ} (hw : 0<w) (hc : 0<c) (cw : c<w) (top : M<1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ {n : ℕ}, 0<n → ∀ p ∈ angularDomain w, p.1≤M →
      angularSlope n (sqrt p.1) p.2 w≤c →
      w^2/(1+w^2)+δ≤p.1*sin p.2^2 ∧ w^2/(1+w^2)+δ≤p.1 := by
  obtain ⟨e,ep,E⟩ := angular_sublevel_edge hw hc cw top
  let h := w^2/(1+w^2)
  have wp : 0<1+w^2 := by positivity
  have hp0 : 0<h := div_pos (sq_pos_of_pos hw) wp
  refine ⟨h*e^2/(1+w^2),by positivity,?_⟩
  intro n hn p hp cut upper
  have H := E hn p hp cut upper
  obtain ⟨hk,ha,dom⟩ := angular_domain_bounds hw hp
  have eqn := angular_heading_slack hk ha hw dom
  have ord := mul_le_mul dom.le ((sq_le_sq₀ ep.le (ep.le.trans H)).mpr H) (sq_nonneg e) (sq_nonneg _)
  have mp := hp0.trans (show h<p.1 from hp.1)
  have q : h*e^2/(1+w^2) ≤ (sqrt p.1*sin p.2)^2-h := (div_le_iff₀ wp).mpr (by rw [mul_comm _ (1+w^2),eqn];exact ord)
  rw [mul_pow,sq_sqrt mp.le] at q
  have low : h+h*e^2/(1+w^2)≤p.1*sin p.2^2 := by linarith only [q]
  exact ⟨low,low.trans (mul_le_of_le_one_right mp.le (sin_sq_le_one _))⟩
end JacobiConcrete.HalfTurn
