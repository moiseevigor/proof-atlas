import SE2Conjugate.PatchEmbedding

noncomputable section
namespace JacobiConcrete
open Set Filter Topology FirstRoot
open scoped Topology

def closedStripTime (v : ℝ × Modulus) := (full v.2 v.2.2.1 v.2.2.2).patchTime v.1

theorem fixed_strip_coordinate_continuous (z : ℝ) :
    Continuous (fun k : Modulus => closedStripTime (z,k)) := by
  by_cases lo : z ≤ 0
  · convert continuous_lower_time using 1
    funext k
    let J := full k k.2.1 k.2.2
    let a : Icc J.p0 J.p1 := ⟨J.p0,left_mem_Icc.mpr J.p0_lt_p1.le⟩
    change (J.patchCoordinate.symm (projIcc 0 1 zero_le_one z)).val=J.p0
    rw [projIcc_of_le_left _ lo]
    let u : Icc (0:ℝ) 1 := ⟨0,by norm_num⟩
    have le : u ≤ J.patchCoordinate a := (J.patchCoordinate a).property.1
    have h := J.patchCoordinate.symm.monotone le
    rw [J.patchCoordinate.symm_apply_apply] at h
    exact le_antisymm h (J.patchCoordinate.symm u).property.1
  by_cases hi : 1 ≤ z
  · convert continuous_upper_time using 1
    funext k
    let J := full k k.2.1 k.2.2
    let b : Icc J.p0 J.p1 := ⟨J.p1,right_mem_Icc.mpr J.p0_lt_p1.le⟩
    change (J.patchCoordinate.symm (projIcc 0 1 zero_le_one z)).val=J.p1
    rw [projIcc_of_right_le _ hi]
    let u : Icc (0:ℝ) 1 := ⟨1,by norm_num⟩
    have le : J.patchCoordinate b ≤ u := (J.patchCoordinate b).property.2
    have h := J.patchCoordinate.symm.monotone le
    rw [J.patchCoordinate.symm_apply_apply] at h
    exact le_antisymm (J.patchCoordinate.symm u).property.2 h
  have w : z∈Ioo (0:ℝ) 1 := ⟨lt_of_not_ge lo,lt_of_not_ge hi⟩
  exact continuous_snd.comp (continuous_subtype_val.comp (atlas_source_embedding.continuous.comp
    ((continuous_const (y := (⟨z,w⟩ : Ioo (0:ℝ) 1))).prodMk continuous_id)))

/-- The order bounds at nearby fixed coordinates control simultaneous variation
in modulus and midpoint coordinate, including both seams. -/
theorem closed_strip_time_continuous : Continuous closedStripTime := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨z,k⟩
  let J := full k k.2.1 k.2.2
  have c : Continuous J.patchTime := continuous_subtype_val.comp
    (J.patchCoordinate.symm.continuous.comp continuous_projIcc)
  have mono (l : Modulus) : Monotone (fun x => closedStripTime (x,l)) := fun _ _ h =>
    (full l l.2.1 l.2.2).patchCoordinate.symm.monotone (monotone_projIcc zero_le_one h)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨y,hy,hay⟩ := (Filter.Eventually.and (p := fun y => y < z) (f := 𝓝[<] z) self_mem_nhdsWithin
      ((c.continuousAt (x:=z)).continuousWithinAt (s:=Iio z) (Ioi_mem_nhds ha))).exists
    have low := ((fixed_strip_coordinate_continuous y).comp
      (continuous_snd (X:=ℝ))).continuousAt (x:=(z,k)) |> fun h => h (Ioi_mem_nhds hay)
    filter_upwards [low, (continuous_fst (Y:=Modulus)).continuousAt (x:=(z,k)) |> fun h => h (Ioi_mem_nhds hy)] with v hv h
    exact hv.trans_le (mono v.2 h.le)
  · intro b hb
    obtain ⟨y,hy,hyb⟩ := (Filter.Eventually.and (p := fun y => z < y) (f := 𝓝[>] z) self_mem_nhdsWithin
      ((c.continuousAt (x:=z)).continuousWithinAt (s:=Ioi z) (Iio_mem_nhds hb))).exists
    have high := ((fixed_strip_coordinate_continuous y).comp
      (continuous_snd (X:=ℝ))).continuousAt (x:=(z,k)) |> fun h => h (Iio_mem_nhds hyb)
    filter_upwards [high, (continuous_fst (Y:=Modulus)).continuousAt (x:=(z,k)) |> fun h => h (Iio_mem_nhds hy)] with v hv h
    exact (mono v.2 h.le).trans_lt hv
end JacobiConcrete
