import SE2Conjugate.LowerSeamEmbedding

noncomputable section
namespace JacobiConcrete
open Set Real Topology FirstRoot

def upperSeamTarget (k : Modulus) : (ℝ × ℝ) × ℝ :=
  let J := core k k.2.1 k.2.2
  let p := J.toJacobiFull.eL 0
  J.halfAngleTarget 1 (J.K-p) (2*J.k*p)

theorem upper_seam_slope (k : Modulus) :
    (upperSeamTarget k).1.2 / (upperSeamTarget k).1.1 = upperPatchSlope k := by
  let J := core k k.2.1 k.2.2
  let F := J.toJacobiFull
  let p := F.p1
  simp only [upperSeamTarget,JacobiCore.half_angle_atlas,one_mul,JacobiCore.sK,mul_one,
    JacobiCore.dK,upperPatchSlope,dif_pos k.2,JacobiFull.upper_slope_factor,JacobiData.a]
  change (J.k * F.toJacobiData.f1 p / J.d p) / (F.toJacobiData.q p * sqrt (1-J.k^2) / J.d p) = _
  rw [div_div_div_cancel_right₀ (J.d_pos p).ne']
  change _ = J.k/sqrt (1-J.k^2)*(F.toJacobiData.f1 p/F.toJacobiData.q p)
  ring

theorem upper_seam_embedding : IsEmbedding upperSeamTarget := by
  let A (k : Modulus) := edgeAmplitude k
  let H (k : Modulus) := upperPatchSlope k
  have ca : Continuous A := continuous_edge_amplitude.domRestrict
  have ch : Continuous H := upper_slope_continuous.domRestrict
  have pair := continuous_subtype_val.prodMk ca
  have cd := speed_joint_continuous.comp pair
  have ce := secondIntegral_joint_continuous.comp pair
  have dn (k : Modulus) : speed k (A k) ≠ 0 := (speed_pos k k.2.1 k.2.2 _).ne'
  have cu : Continuous (fun k : Modulus => (upperSeamTarget k).1.1) := by
    have root : Continuous (fun k : Modulus => sqrt (1-(k:ℝ)^2)) := by fun_prop
    convert ((continuous_upper_time.sub ce).mul root).div cd dn using 1
    funext k
    simp only [upperSeamTarget,JacobiCore.half_angle_atlas,one_mul,JacobiCore.dK,
      Function.comp_def,Pi.div_apply,Pi.mul_apply,Pi.sub_apply,A,edgeAmplitude,dif_pos k.2]
    rfl
  have cf : Continuous upperSeamTarget := by
    convert (cu.prodMk (ch.mul cu)).prodMk (continuous_const (y := (0:ℝ))) using 1
    funext k
    have spec := (core k k.2.1 k.2.2).upper_seam_coordinates
    exact Prod.ext (Prod.ext rfl ((div_eq_iff spec.1.ne').mp (upper_seam_slope k))) spec.2.2
  have hm : StrictMono H := fun x y h => upper_slope_strictMono x.2 y.2 h
  let : PreconnectedSpace Modulus := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have emb := hm.isEmbedding_of_ordConnected (isPreconnected_range ch).ordConnected
  let P := {T : (ℝ × ℝ) × ℝ // 0 < T.1.1}
  let f (k : Modulus) : P := ⟨upperSeamTarget k,((core k k.2.1 k.2.2).upper_seam_coordinates).1⟩
  let g (T : P) := T.val.1.2 / T.val.1.1
  have cg : Continuous g := by unfold g; fun_prop (disch := intro T; exact T.property.ne')
  have eq : g ∘ f = H := funext upper_seam_slope
  have ef : IsEmbedding f := .of_comp (cf.subtype_mk _) cg (eq.symm ▸ emb)
  exact IsEmbedding.subtypeVal.comp ef
end JacobiConcrete
