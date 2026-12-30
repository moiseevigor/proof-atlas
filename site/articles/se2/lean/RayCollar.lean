import SE2Conjugate.ParityRayBase

noncomputable section
namespace JacobiConcrete
open Set Real

/-- On a positive symmetric ray below its first join, the count jumps from
zero to one strictly after the separatrix radius. -/
theorem ray_collar_count {α R : ℝ} (ha : α∈Ioo 0 (π/2)) (Rp : 0<R)
    (upper : R<Seam.joinRadius 0 (sin α)) :
    (signedRayFiber α R).encard = if 2*(artanh (sin α)-sin α)<R then 1 else 0 := by
  classical
  let s := sin α
  have hs : s∈Ioo (0:ℝ) 1 := ⟨sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos]),
    (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2).trans_eq sin_pi_div_two⟩
  have Q : 0≤artanh s-s := by
    rw [← Seam.short_at_one hs.1 hs.2]
    exact intervalIntegral.integral_nonneg hs.1.le (fun x _ => by unfold Seam.shortDensity; positivity)
  have hi : R<(1/2:ℝ)*Floquet.length s := by simpa [Seam.joinRadius,s] using upper
  have L : 0<Floquet.length s := by linarith
  have cut {n : ℕ} (hn : 0<n) : R<Seam.threshold n s := by
    obtain ⟨c,hc,hmin,he⟩ := Seam.threshold_attained hs.1 hs.2 hn
    rw [he]
    have low := (Seam.minimum_bounds hs.1 hs.2 hn hc hmin).1
    have one : (1:ℝ)≤n := by exact_mod_cast hn
    change 0≤artanh s-s at Q
    linarith [mul_le_mul_of_nonneg_right one L.le]
  have cusp (n : ℕ) : R<maxwellTransitionRadius n α := by
    have next := maxwell_transition_lower n ha
    change ((n:ℝ)+1/2)*Floquet.length s < _ at next
    nlinarith only [hi,next,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) L.le]
  have B : {n : ℕ | 0<n ∧ Seam.threshold n s<R}=∅ := eq_empty_iff_forall_notMem.mpr
    (fun n h => (cut h.1).not_gt h.2)
  have E : {n : ℕ | 0<n ∧ Seam.threshold n s=R}=∅ := eq_empty_iff_forall_notMem.mpr
    (fun n h => (cut h.1).ne' h.2)
  have M : {n : ℕ | maxwellTransitionRadius n α<R}=∅ := eq_empty_iff_forall_notMem.mpr
    (fun n h => (cusp n).not_gt h)
  rw [signed_ray_count ha Rp]
  dsimp only [s] at B E
  simp only [B,E,M,ncard_empty,Nat.cast_zero,mul_zero,add_zero]

/-- The unique entering source has completed zero physical periods. -/
theorem ray_collar_period_zero {α R : ℝ} (ha : α∈Ioo 0 (π/2))
    (hr : R∈Ioo (2*(artanh (sin α)-sin α)) (Seam.joinRadius 0 (sin α))) :
    ∃ x : RaySource, signedRayFiber α R={x} ∧
      ∃ hk : x.2.1∈Ioo (0:ℝ) 1, (core x.2.1 hk.1 hk.2).periodCount x.2.2.2=0 := by
  obtain ⟨x,eq,early⟩ := ray_base_before_quarter ha hr
  have hit : x∈signedRayFiber α R := eq.symm ▸ mem_singleton x
  obtain ⟨hk,_,_,_,_,_,_⟩ := hit
  refine ⟨x,eq,hk,Nat.floor_eq_zero.mpr ?_⟩
  have kpos := hk.1
  have Kpos : 0 < K x.2.1 := (core x.2.1 hk.1 hk.2).K_pos
  change x.2.2.2 / (4*(x.2.1*K x.2.1)) < 1
  apply (div_lt_iff₀ (by positivity)).mpr
  have small := (div_lt_iff₀ (by positivity)).mp early
  nlinarith [mul_pos kpos Kpos]

end JacobiConcrete
