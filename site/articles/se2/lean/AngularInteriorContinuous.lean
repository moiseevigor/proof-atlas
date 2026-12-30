import SE2Conjugate.AngularSublevelDrift
import SE2Conjugate.Modulus
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder
theorem angular_interior_continuous (n : ℕ) {w : ℝ} (hw : 0<w) :
    ContinuousOn (fun p : ℝ × ℝ => angularSlope n (sqrt p.1) p.2 w) (angularDomain w) := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  let k := fun v : ℝ × ℝ => sqrt v.1
  let d := fun v : ℝ × ℝ => speed (k v) v.2
  let z := fun v : ℝ × ℝ => sqrt (1-(w*d v/(k v*sin v.2))^2)
  let q := fun v : ℝ × ℝ => periodDrift n (k v) v.2
  obtain ⟨hk,ha,dom⟩ := angular_domain_bounds hw hp
  have kp := hk.1
  have kl := hk.2
  have sa := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have kc : ContinuousAt k p := (continuous_sqrt.comp continuous_fst).continuousAt
  have ac : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) p := continuous_snd.continuousAt
  have dc : ContinuousAt d p := speed_joint_continuous.continuousAt.comp (kc.prodMk ac)
  have zc : ContinuousAt z p := by
    apply ContinuousAt.sqrt
    exact continuousAt_const.sub (((continuousAt_const.mul dc).div (kc.mul (continuous_sin.continuousAt.comp ac)) (mul_pos kp sa).ne').pow 2)
  have arc (A : ℝ × ℝ → ℝ) (H : ContinuousAt A p) : ContinuousAt (fun v => arcDrift (k v) (A v)) p := by
    let pair := fun v : ℝ × ℝ => (k v,A v)
    have Hpair : ContinuousAt pair p := kc.prodMk H
    exact ((firstIntegral_joint_continuousAt (k p) (A p) kp kl).comp (f:=pair) Hpair).sub
      (secondIntegral_joint_continuous.continuousAt.comp (f:=pair) Hpair)
  have qc : ContinuousAt q p := (continuousAt_const.mul (arc (fun _ => π/2) continuousAt_const)).add (arc _ ac)
  have gap : 0<arcDrift (k p) (π/2) := sub_pos.mpr (by simpa only [full_K,full_E,K] using (full _ kp kl).E_lt_K)
  have base : 0≤arcDrift (k p) p.2 := by simpa [arcDrift,firstIntegral_zero,secondIntegral_zero] using arc_drift_angle_mono hk ha.1.le
  have qp : 0≤q p := add_nonneg (mul_nonneg (by positivity) gap.le) base
  have den := ((angular_denominator_bound hk ha hw dom).2.2 (q p) qp).1.ne'
  exact (((continuousAt_const.sub ((kc.pow 2).mul (zc.pow 2))).sqrt).mul qc).div
    ((kc.mul zc).mul (((continuous_cos.continuousAt.comp ac).mul qc).add (dc.mul (continuous_sin.continuousAt.comp ac)))) den

end JacobiConcrete.HalfTurn
