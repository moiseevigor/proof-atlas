import SE2Conjugate.FirstSeamCoordinates
import SE2Conjugate.MaxwellBranch
import SE2Conjugate.ProjectionRolle

noncomputable section
namespace JacobiConcrete
open Set Real Topology FirstRoot

def lowerSeamTarget (k : Modulus) : (ℝ × ℝ) × ℝ :=
  let J := core k k.2.1 k.2.2
  let p := J.toJacobiFull.pL 0
  J.halfAngleTarget 1 (0-p) (2*J.k*p)

theorem lower_seam_continuous : Continuous lowerSeamTarget := by
  let A (k : Modulus) := maxwellAmplitude 0 k
  let p (k : Modulus) := (full k k.2.1 k.2.2).p0
  have ca : Continuous A := continuous_iff_continuousAt.mpr fun k =>
    (maxwell_amplitude_derivative 0 k.2).continuousAt.comp continuousAt_subtype_val
  have cp : Continuous p := continuous_lower_time
  have pair := continuous_subtype_val.prodMk ca
  have cd := speed_joint_continuous.comp pair
  have ce := secondIntegral_joint_continuous.comp pair
  have dn (k : Modulus) : speed k (A k) ≠ 0 := by
    exact (speed_pos k k.2.1 k.2.2 _).ne'
  have cu := (cp.sub ce).div cd dn
  have cw := (continuous_subtype_val.neg.mul (continuous_sin.comp ca)).div cd dn
  convert (cu.prodMk (continuous_const (y := (0:ℝ)))).prodMk cw using 1
  funext k
  simp only [lowerSeamTarget,JacobiCore.half_angle_atlas,JacobiCore.d0,JacobiCore.s0,
    JacobiCore.c0,one_mul,mul_one,mul_zero,zero_div,Function.comp_def]
  dsimp [A,maxwellAmplitude]
  rw [dif_pos k.2]
  rfl

/-- On U > 0 the explicit inverse is continuous and restricts to the seam modulus. -/
theorem lower_seam_embedding : IsEmbedding lowerSeamTarget := by
  let H := {T : (ℝ × ℝ) × ℝ // 0 < T.1.1}
  have spec (k : Modulus) := (core k k.2.1 k.2.2).lower_seam_recovers_modulus
  let f (k : Modulus) : H := ⟨lowerSeamTarget k,(spec k).1⟩
  let inv (T : H) := sqrt (T.val.2^2*(1+T.val.1.1^2)/(T.val.1.1^2*(1+T.val.2^2)))
  have cinv : Continuous inv := by
    unfold inv
    fun_prop (disch := intro T; exact mul_ne_zero (pow_ne_zero _ T.property.ne') (by positivity))
  have eq : inv ∘ f = (Subtype.val : Modulus → ℝ) := by
    funext k
    change sqrt _ = (k:ℝ)
    exact (congrArg sqrt (spec k).2.2.2.symm).trans (sqrt_sq k.2.1.le)
  have emb : IsEmbedding f := .of_comp (lower_seam_continuous.subtype_mk _) cinv
    (eq.symm ▸ IsEmbedding.subtypeVal)
  exact IsEmbedding.subtypeVal.comp emb
end JacobiConcrete
