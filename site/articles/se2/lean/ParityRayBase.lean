import SE2Conjugate.SeamReflection
import SE2Conjugate.CovectorChart

noncomputable section
namespace JacobiConcrete
open Set Real

private theorem ray_sine_range {α : ℝ} (ha : α∈Ioo 0 (π/2)) : sin α∈Ioo (0:ℝ) 1 :=
  ⟨sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos]),
    (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2).trans_eq sin_pi_div_two⟩

private theorem short_boundary_nonneg {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) : 0≤artanh s-s := by
  rw [← Seam.short_at_one hs.1 hs.2]
  exact intervalIntegral.integral_nonneg hs.1.le (fun x _ => by unfold Seam.shortDensity; positivity)

theorem one_source_ray_interval {α R : ℝ} (ha : α∈Ioo 0 (π/2))
    (hr : R∈Ioo (2*(artanh (sin α)-sin α)) (Seam.joinRadius 0 (sin α))) :
    (signedRayFiber α R).encard=1 := by
  classical
  let s := sin α
  have hs := ray_sine_range ha
  have Q := short_boundary_nonneg hs
  have Rp : 0<R := by linarith [hr.1]
  have hi : R<(1/2:ℝ)*Floquet.length s := by simpa [Seam.joinRadius,s] using hr.2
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
  simp only [if_pos hr.1,B,E,M,ncard_empty,Nat.cast_zero,mul_zero,add_zero]

abbrev RaySource := ℝ×(ℝ×ℝ×ℝ)

/-- The unique source is on the short branch and has half-time below K. -/
theorem ray_base_before_quarter {α R : ℝ} (ha : α∈Ioo 0 (π/2))
    (hr : R∈Ioo (2*(artanh (sin α)-sin α)) (Seam.joinRadius 0 (sin α))) :
    ∃ x : RaySource, signedRayFiber α R={x} ∧ x.2.2.2/(2*x.2.1)<K x.2.1 := by
  let s := sin α
  have hs := ray_sine_range ha
  have Rp : 0<R := by linarith [hr.1,short_boundary_nonneg hs]
  obtain ⟨m,hm,hmR⟩ := (Seam.zero_short_range hs.1 hs.2).surjOn hr
  let k := sqrt m
  have hk : k ∈ Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr ((sq_nonneg _).trans_lt hm.1),by simpa [k] using sqrt_lt_sqrt ((sq_nonneg _).trans hm.1.le) hm.2⟩
  have sk : s<k := by nlinarith only [sq_sqrt ((sq_nonneg _).trans hm.1.le),hm.1,hk.1,hs.1,show k=sqrt m from rfl,show s=sin α from rfl]
  let z := Seam.decode s 0 (false,m)
  have tag : (false,m)∈Seam.cellParameters s R 0 := Or.inl (Or.inl ⟨m,⟨hm,hmR⟩,rfl⟩)
  have cell := (Seam.parameter_source_bijection hs.1 hs.2 R 0).mapsTo tag
  have pose : z∈physicalRayFiber α R := (physical_ray_partition ha Rp).symm ▸ Or.inl (mem_iUnion.mpr ⟨0,cell⟩)
  obtain ⟨h,ph,ht,hθ,hx,hy⟩ := pose
  have hit : ((1:ℝ),z)∈signedRayFiber α R := ⟨h,by norm_num,ph,ht,hθ,hx,hy⟩
  obtain ⟨v,hv⟩ := encard_eq_one.mp (one_source_ray_interval ha hr)
  rw [hv] at hit
  have eq : ((1:ℝ),z)=v := hit
  refine ⟨(1,z),eq ▸ hv,?_⟩
  have quarter := Seam.quarter_spec hk hs.1 sk.le
  have small := quarter.1.2.lt_of_ne (fun e => sk.ne (quarter.2.2.mp e))
  change (k*(4*K k-2*(if false=true then Seam.quarterPhase s k else 2*K k-Seam.quarterPhase s k))+(↑(0:ℕ):ℝ)*(4*(k*K k)))/(2*k)<K k
  simp only [Bool.false_eq_true,if_false,Nat.cast_zero,zero_mul,add_zero]
  apply (div_lt_iff₀ (by linarith [hk.1])).mpr
  change Seam.quarterPhase s k<K k at small
  nlinarith only [mul_pos hk.1 (sub_pos.mpr small)]

private def shortSingleton (α R : ℝ) :=
  ∃ x : RaySource, signedRayFiber α R={x} ∧ x.2.2.2/(2*x.2.1)<K x.2.1

private theorem reflect_singleton {α R : ℝ} (h : shortSingleton α R) : shortSingleton (-α) R := by
  obtain ⟨x,eq,early⟩ := h
  exact ⟨reflectPhase x,by rw [ray_reflection_image,eq,image_singleton],early⟩

private theorem negate_singleton {α R : ℝ} (h : shortSingleton α R) : shortSingleton α (-R) := by
  obtain ⟨x,eq,early⟩ := h
  exact ⟨flipSign x,by rw [ray_negation_image,eq,image_singleton],early⟩

/-- All four reflected ray fibers are singletons and have no nonzero
stationary variation of the physical endpoint. -/
theorem signed_regular_base_interval {α R : ℝ} (ha : |α|∈Ioo 0 (π/2))
    (hr : |R|∈Ioo (2*(artanh (sin |α|)-sin |α|)) (Seam.joinRadius 0 (sin |α|))) :
    ∃ x : RaySource, signedRayFiber α R={x} ∧
      ¬ AmplitudeChart.StationaryVariation x.1 ![x.2.2.2,x.2.1*x.2.2.1,x.2.1] := by
  have H : shortSingleton |α| |R| := ray_base_before_quarter ha hr
  have A : shortSingleton α |R| := by
    rcases le_or_gt 0 α with h | h
    · simpa [abs_of_nonneg h] using H
    · simpa [abs_of_neg h] using reflect_singleton H
  have B : shortSingleton α R := by
    rcases le_or_gt 0 R with h | h
    · simpa [abs_of_nonneg h] using A
    · simpa [abs_of_neg h] using negate_singleton A
  obtain ⟨x,eq,early⟩ := B
  have hit : x∈signedRayFiber α R := eq.symm ▸ mem_singleton x
  obtain ⟨hk,hs,_,ht,_,_,_⟩ := hit
  let k := x.2.1
  let p := x.2.2.2/(2*k)
  let F := full k hk.1 hk.2
  have low : 0<p := div_pos ht (mul_pos (by norm_num) hk.1)
  have before : p<F.p0 := by
    have H := (F.pL_mem 0).1
    change p<K k at early
    have lower : F.K<F.pL 0 := by simpa using H
    exact early.trans lower
  have J := F.J2_pos_before_p0 ⟨low,before⟩ (x.2.2.1+p)
  have no := (AmplitudeChart.stationaryVariation_scaled x.1 hs k hk.1 hk.2 x.2.2.1 p).not.mpr J.ne'
  have clock : 2*k*p=x.2.2.2 := by dsimp [p]; field_simp [show k≠0 from hk.1.ne']
  exact ⟨x,eq,clock ▸ no⟩

/-- Every strict unsigned half-heading has a nonempty interval of eligible radii. -/
theorem regular_base_radius_exists {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    ∃ R>0, R∈Ioo (2*(artanh (sin α)-sin α)) (Seam.joinRadius 0 (sin α)) := by
  have hs := ray_sine_range ha
  have m := exists_between (show sin α^2<1 by nlinarith [mul_pos (sub_pos.mpr hs.2) (add_pos hs.1 zero_lt_one)])
  obtain ⟨m,hm⟩ := m
  have inside := (Seam.zero_short_range hs.1 hs.2).mapsTo hm
  exact ⟨_,by linarith [inside.1,short_boundary_nonneg hs],inside⟩

theorem reflected_regular_base {α R : ℝ} (ha : α∈Ioo 0 (π/2)) (rp : 0<R)
    (inside : R∈Ioo (2*(artanh (sin α)-sin α)) (Seam.joinRadius 0 (sin α))) (a b : Bool) :
    let A := (if b then 1 else -1)*α
    let r := (if a then 1 else -1)*R
    ∃ x : RaySource, signedRayFiber A r={x} ∧
        ¬ AmplitudeChart.StationaryVariation x.1 ![x.2.2.2,x.2.1*x.2.2.1,x.2.1] := by
  intro A r
  have B : |A|=α := by cases b <;> simp [A,abs_of_pos ha.1]
  have C : |r|=R := by cases a <;> simp [r,abs_of_pos rp]
  exact signed_regular_base_interval (by rwa [B]) (by rwa [B,C])
end JacobiConcrete
