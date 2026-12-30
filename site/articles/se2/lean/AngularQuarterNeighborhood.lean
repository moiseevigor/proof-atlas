import SE2Conjugate.AngularQuarterSlope
import SE2Conjugate.Modulus

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology SE2Inverse.PairOrder

/-- Continuity uses the genuine two-variable elliptic integrals, since the
modulus may vary while the amplitude approaches a quarter turn. -/
theorem angular_quarter_continuous (n : ℕ) {m w : ℝ} (hw : 0<w)
    (floor : w^2/(1+w^2)<m) (top : m<1) :
    ContinuousAt (fun p : ℝ × ℝ => angularSlope n (sqrt p.1) p.2 w) (m,π/2) := by
  let p : ℝ × ℝ := (m,π/2)
  let k := fun v : ℝ × ℝ => sqrt v.1
  let d := fun v : ℝ × ℝ => speed (k v) v.2
  let z := fun v : ℝ × ℝ => sqrt (1-(w*d v/(k v*sin v.2))^2)
  let q := fun v : ℝ × ℝ => periodDrift n (k v) v.2
  have mp := (div_pos (sq_pos_of_pos hw) (by positivity : 0<1+w^2)).trans floor
  have kp := sqrt_pos.mpr mp
  have kl : sqrt m<1 := by simpa using sqrt_lt_sqrt mp.le top
  have kc : ContinuousAt k p := (continuous_sqrt.comp continuous_fst).continuousAt
  have ac : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) p := continuous_snd.continuousAt
  have dc : ContinuousAt d p := speed_joint_continuous.continuousAt.comp (kc.prodMk ac)
  have zc : ContinuousAt z p := by
    apply ContinuousAt.sqrt
    exact continuousAt_const.sub (((continuousAt_const.mul dc).div (kc.mul (continuous_sin.continuousAt.comp ac)) (by simpa [k,p] using kp.ne')).pow 2)
  have arc (A : ℝ × ℝ → ℝ) (H : ContinuousAt A p) : ContinuousAt (fun v => arcDrift (k v) (A v)) p := by
    let pair := fun v : ℝ × ℝ => (k v,A v)
    have Hpair : ContinuousAt pair p := kc.prodMk H
    exact ((firstIntegral_joint_continuousAt (k p) (A p) kp kl).comp (f:=pair) Hpair).sub
      (secondIntegral_joint_continuous.continuousAt.comp (f:=pair) Hpair)
  have qc : ContinuousAt q p := (continuousAt_const.mul (arc (fun _ => π/2) continuousAt_const)).add (arc _ ac)
  have kz := (angular_quarter_factors hw floor top).1
  have prodpos : 0<k p*z p := by simpa only [k,p,z,d,sin_pi_div_two,mul_one,kz] using
      (mul_pos (sqrt_pos.mpr (sub_pos.mpr floor)) (sqrt_pos.mpr (show 0<1+w^2 by positivity)))
  have den : k p*z p*(cos p.2*q p+d p*sin p.2)≠0 := by
    simpa only [p,cos_pi_div_two,sin_pi_div_two,zero_mul,zero_add,mul_one] using
      (mul_pos prodpos (speed_pos _ kp kl (π/2))).ne'
  exact (((continuousAt_const.sub ((kc.pow 2).mul (zc.pow 2))).sqrt).mul qc).div
    ((kc.mul zc).mul (((continuous_cos.continuousAt.comp ac).mul qc).add (dc.mul (continuous_sin.continuousAt.comp ac)))) den

/-- Compactness turns local inequalities into one amplitude neighborhood
which works for the entire compact modulus set. -/
theorem angular_uniform_of_quarter (n : ℕ) {w : ℝ} {M : Set ℝ} (hw : 0<w) (compact : IsCompact M)
    (inside : M ⊆ Ioo (w^2/(1+w^2)) 1)
    (above : ∀ m ∈ M, w<angularSlope n (sqrt m) (π/2) w) :
    ∀ᶠ A in 𝓝 (π/2), ∀ m ∈ M, w<angularSlope n (sqrt m) A w := by
  let good := {p : ℝ × ℝ | w<angularSlope n (sqrt p.1) p.2 w}
  have local_mem (m : ℝ) (hm : m∈M) : good∈𝓝 m ×ˢ 𝓝 (π/2) := by
    rw [← nhds_prod_eq]
    exact (angular_quarter_continuous n hw (inside hm).1 (inside hm).2).eventually (lt_mem_nhds (above m hm))
  obtain ⟨u,hu,v,hv,h⟩ := Filter.mem_prod_iff.mp (compact.mem_nhdsSet_prod_of_forall local_mem)
  exact mem_of_superset hv (fun A hA m hm => h (a:=(m,A)) ⟨subset_of_mem_nhdsSet hu hm,hA⟩)
end JacobiConcrete.HalfTurn
