import SE2Conjugate.AngularThresholdMinimum
import SE2Conjugate.AngularSublevelGeometry
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

theorem angular_domain_bounds {w : ℝ} (hw : 0<w) {p : ℝ × ℝ} (hp : p∈angularDomain w) :
    sqrt p.1∈Ioo (0:ℝ) 1 ∧ p.2∈Ioo (0:ℝ) (π/2) ∧ w^2/(1+w^2)<(sqrt p.1*sin p.2)^2 := by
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
  exact ⟨⟨sk,sl⟩,⟨(arcsin_pos.mpr root).trans lo,hi⟩,dom⟩

theorem angular_sublevel_drift {n : ℕ} (hn : 0<n) {w c : ℝ} (hw : 0<w) (cw : c<w)
    {p : ℝ × ℝ} (hp : p∈angularDomain w) (sublevel : angularSlope n (sqrt p.1) p.2 w≤c) :
    let k := sqrt p.1
    let q := periodDrift n k p.2
    2*(n:ℝ)*arcDrift k (π/2)≤q ∧ q<c/(w-c) := by
  intro k q
  obtain ⟨hk,ha,dom⟩ := angular_domain_bounds hw hp
  let d := speed k p.2
  let z := sqrt (1-(w*d/(k*sin p.2))^2)
  let D := sqrt (1-k^2*z^2)
  let den := k*z*(cos p.2*q+d*sin p.2)
  have gap : 0<arcDrift k (π/2) := sub_pos.mpr (by simpa only [full_K,full_E,K] using (full k hk.1 hk.2).E_lt_K)
  have base : 0≤arcDrift k p.2 := by simpa [arcDrift,firstIntegral_zero,secondIntegral_zero] using arc_drift_angle_mono hk ha.1.le
  have lower : 2*(n:ℝ)*arcDrift k (π/2)≤q := le_add_of_nonneg_right base
  have qp : 0<q := (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hn)) gap).trans_le lower
  obtain ⟨denp,H⟩ := (angular_denominator_bound hk ha hw dom).2.2 q qp.le
  change 0<den at denp
  change w*den<D*(q+1) at H
  change D*q/den≤c at sublevel
  have upper := (div_le_iff₀ denp).mp sublevel
  have strict : (w*q)*den < (c*(q+1))*den := by
    nlinarith only [mul_lt_mul_of_pos_right H qp,mul_le_mul_of_nonneg_right upper (show 0≤q+1 by linarith)]
  have out := lt_of_mul_lt_mul_right strict denp.le
  exact ⟨lower,(lt_div_iff₀ (sub_pos.mpr cw)).mpr (by linarith only [out])⟩
end JacobiConcrete.HalfTurn
