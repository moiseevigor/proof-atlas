import SE2Conjugate.AngularThresholdOrder

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- Domain in the manuscript's squared modulus and acute amplitude. -/
def angularDomain (w : ℝ) : Set (ℝ × ℝ) := {p |
  let h := w^2/(1+w^2)
  h<p.1 ∧ p.1<1 ∧ arcsin (sqrt (h/p.1))<p.2 ∧ p.2<π/2}

theorem angular_period_order {w : ℝ} (hw : 0<w) {p : ℝ × ℝ} (hp : p∈angularDomain w)
    {i j : ℕ} (hij : i<j) :
    angularSlope i (sqrt p.1) p.2 w < angularSlope j (sqrt p.1) p.2 w := by
  let h := w^2/(1+w^2)
  obtain ⟨floor,top,lo,hi⟩ := hp
  have hp0 : 0<h := div_pos (sq_pos_of_pos hw) (by positivity)
  have mp := hp0.trans floor
  have sk := sqrt_pos.mpr mp
  have sl : sqrt p.1<1 := by simpa using sqrt_lt_sqrt mp.le top
  have root := sqrt_pos.mpr (div_pos hp0 mp)
  have cut : sqrt (h/p.1)<1 := by simpa using sqrt_lt_sqrt (div_pos hp0 mp).le ((div_lt_one mp).mpr floor)
  have sa := sin_lt_sin_of_lt_of_le_pi_div_two (neg_pi_div_two_le_arcsin _) hi.le lo
  change sin (arcsin (sqrt (h/p.1))) < sin p.2 at sa
  rw [sin_arcsin (by linarith) cut.le] at sa
  have sq := (sq_lt_sq₀ root.le (root.trans sa).le).mpr sa
  rw [sq_sqrt (div_pos hp0 mp).le] at sq
  have dom : h<(sqrt p.1*sin p.2)^2 := by rw [mul_pow,sq_sqrt mp.le]; simpa [mul_comm] using (div_lt_iff₀ mp).mp sq
  exact (angular_slope_difference ⟨sk,sl⟩ ⟨(arcsin_pos.mpr root).trans lo,hi⟩ hw dom hij).2

/-- Evaluating both slopes at the later period's minimizer transfers strict
pointwise order to any two attained threshold values. -/
theorem angular_minimum_order {w : ℝ} (hw : 0<w) {i j : ℕ} (ij : i<j)
    {u v : ℝ} (lower : ∀ p ∈ angularDomain w, u≤angularSlope i (sqrt p.1) p.2 w)
    (attained : ∃ p ∈ angularDomain w, angularSlope j (sqrt p.1) p.2 w=v) :
    u<v := by
  obtain ⟨p,hp,rfl⟩ := attained
  exact (lower p hp).trans_lt (angular_period_order hw hp ij)
end JacobiConcrete.HalfTurn
