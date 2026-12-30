import SE2Conjugate.EdgeFactorRates

noncomputable section
namespace JacobiConcrete
open Set Filter
open scoped Topology

/-- Each positive slope has exactly one upper-seam modulus. -/
theorem unique_slope_threshold {h : ℝ} (hh : 0<h) :
    ∃! k : ℝ, k∈Ioo (0:ℝ) 1 ∧ upperPatchSlope k=h := by
  obtain ⟨x,hx,lo⟩ := (Filter.Eventually.and (p := fun k : ℝ => k∈Ioo 0 1)
    (Ioo_mem_nhdsGT zero_lt_one) (upper_slope_zero.eventually (Iio_mem_nhds hh))).exists
  obtain ⟨y,hy,hi⟩ := (Filter.Eventually.and (p := fun k : ℝ => k∈Ioo x 1)
    (Ioo_mem_nhdsLT hx.2) (upper_slope_infty.eventually_gt_atTop h)).exists
  have sub : Icc x y ⊆ Ioo (0:ℝ) 1 := fun k hk => ⟨hx.1.trans_le hk.1,hk.2.trans_lt hy.2⟩
  obtain ⟨k,hk,hv⟩ := intermediate_value_Icc hy.1.le (upper_slope_continuous.mono sub)
    (show h∈Icc (upperPatchSlope x) (upperPatchSlope y) from ⟨lo.le,hi.le⟩)
  exact ⟨k,⟨sub hk,hv⟩,fun z hz => upper_slope_strictMono.injOn hz.1 (sub hk) (hz.2.trans hv.symm)⟩

/-- On the fundamental patch the open slope level has one point above each
modulus beyond its threshold, and none at or below it. -/
theorem open_slope_fiber {h κ k : ℝ} (hh : 0<h) (hκ : κ∈Ioo (0:ℝ) 1)
    (eq : upperPatchSlope κ=h) (hk : k∈Ioo (0:ℝ) 1) :
    let J := full k hk.1 hk.2
    (∃! p, p∈Ioo J.p0 J.p1 ∧ J.patchSlope p=h) ↔ κ<k := by
  intro J
  obtain ⟨mono,im⟩ := J.patch_slope_range
  have endval : J.patchSlope J.p1=upperPatchSlope k := by simp [upperPatchSlope,J,hk]
  have low : J.patchSlope J.p0=0 := by
    unfold JacobiFull.patchSlope JacobiData.a
    change _*(J.toJacobiData.f1 (J.pL 0)/_)*_=0
    simp [J.f1_pL]
  constructor
  · rintro ⟨p,⟨hp,ph⟩,_⟩
    have lt := mono (Ioo_subset_Icc_self hp) (right_mem_Icc.mpr J.p0_lt_p1.le) hp.2
    rw [ph,endval,← eq] at lt
    exact (upper_slope_strictMono.lt_iff_lt hκ hk).mp lt
  · intro lt
    have top := upper_slope_strictMono hκ hk lt
    rw [eq,←endval] at top
    obtain ⟨p,hp,ph⟩ := im.symm ▸ (show h∈Icc 0 (J.patchSlope J.p1) from ⟨hh.le,top.le⟩)
    have pl : J.p0<p := lt_of_le_of_ne hp.1 (fun z => by rw [← z,low] at ph; exact hh.ne ph)
    have pr : p<J.p1 := lt_of_le_of_ne hp.2 (fun z => by rw [z] at ph; exact top.ne ph.symm)
    exact ⟨p,⟨⟨pl,pr⟩,ph⟩,fun y hy => mono.injOn (Ioo_subset_Icc_self hy.1) hp (hy.2.trans ph.symm)⟩

/-- Above a positive level the projected set of moduli is exactly the
open interval from its upper-seam modulus to one. -/
theorem slope_level_moduli {h κ : ℝ} (hh : 0<h) (hκ : κ∈Ioo (0:ℝ) 1)
    (eq : upperPatchSlope κ=h) :
    {k : ℝ | ∃ hk : k∈Ioo (0:ℝ) 1, ∃ p,
      p∈Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1 ∧
        (full k hk.1 hk.2).patchSlope p=h} = Ioo κ 1 := by
  ext k
  constructor
  · rintro ⟨hk,p,hp,ph⟩
    let J := full k hk.1 hk.2
    have mono := J.patch_slope_range.1
    have unique : ∃! z, z∈Ioo J.p0 J.p1 ∧ J.patchSlope z=h :=
      ⟨p,⟨hp,ph⟩,fun y hy => mono.injOn (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hp) (hy.2.trans ph.symm)⟩
    exact ⟨(open_slope_fiber hh hκ eq hk).mp unique,hk.2⟩
  · intro hk
    have dom : k∈Ioo (0:ℝ) 1 := ⟨hκ.1.trans hk.1,hk.2⟩
    exact ⟨dom,((open_slope_fiber hh hκ eq dom).mpr hk.1).exists⟩

end JacobiConcrete
