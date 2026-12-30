import SE2Conjugate.AngularSliceRange
import SE2Conjugate.UmbilicCoordinates

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder
open scoped ContDiff

/-- All positive-heading angular slopes are smooth in physical
squared-modulus and amplitude coordinates on their open source domain. -/
theorem angular_slope_smooth (n : ℕ) {w : ℝ} (hw : 0<w) {p : ℝ×ℝ} (mem : p∈angularDomain w) :
    ContDiffAt ℝ ∞ (fun v : ℝ×ℝ => angularSlope n (sqrt v.1) v.2 w) p := by
  let k := fun v : ℝ×ℝ => sqrt v.1
  let d := fun v : ℝ×ℝ => speed (k v) v.2
  let z := fun v : ℝ×ℝ => sqrt (1-(w*d v/(k v*sin v.2))^2)
  let q := fun v : ℝ×ℝ => periodDrift n (k v) v.2
  obtain ⟨hk,ha,dom⟩ := angular_domain_bounds hw mem
  have pos := angular_denominator_bound hk ha hw dom
  have sa := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have ck : ContDiffAt ℝ ∞ k p := contDiffAt_fst.sqrt (sqrt_pos.mp hk.1).ne'
  have cd : ContDiffAt ℝ ∞ d p := by
    dsimp only [d,speed]
    exact (contDiffAt_const.sub ((ck.pow 2).mul (contDiffAt_snd.sin.pow 2))).sqrt
      (radicand_pos _ hk.1 hk.2 _).ne'
  have cz : ContDiffAt ℝ ∞ z p :=
    (contDiffAt_const.sub (((contDiffAt_const.mul cd).div (ck.mul contDiffAt_snd.sin)
      (mul_pos hk.1 sa).ne').pow 2)).sqrt (sqrt_pos.mp pos.1).ne'
  have cD : ContDiffAt ℝ ∞ (fun v => sqrt (1-(k v)^2*(z v)^2)) p :=
    (contDiffAt_const.sub ((ck.pow 2).mul (cz.pow 2))).sqrt (sqrt_pos.mp pos.2.1).ne'
  have arc (a : ℝ×ℝ → ℝ) (ca : ContDiffAt ℝ ∞ a p) : ContDiffAt ℝ ∞ (fun v => arcDrift (k v) (a v)) p := by
    have I := incomplete_integrals_smooth (z:=(k p,a p)) hk
    exact (I.1.sub I.2).comp (f:=fun v => (k v,a v)) p (ck.prodMk ca)
  have cq : ContDiffAt ℝ ∞ q p := (contDiffAt_const.mul (arc (fun _ => π/2) contDiffAt_const)).add (arc _ contDiffAt_snd)
  exact (cD.mul cq).div ((ck.mul cz).mul ((contDiffAt_snd.cos.mul cq).add (cd.mul contDiffAt_snd.sin)))
    (angular_residual_identity (b:=0) hw mem n).1.ne'

end JacobiConcrete.HalfTurn
