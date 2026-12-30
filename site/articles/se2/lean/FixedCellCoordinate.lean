import SE2Conjugate.FixedCellPrefactor
import Mathlib.Analysis.Calculus.FDeriv.Extend

noncomputable section
namespace SE2Inverse.Boundary
open Real Set Filter JacobiConcrete JacobiConcrete.Seam
open scoped Topology

/-- A signed continuation of the exponential of minus half the cell drift. -/
def cellCoordinate (m : ℝ) :=
  if m<1 then exp (-cellDrift m/2) else (1-m)*exp (-driftEndpoint/2)

theorem cell_coordinate_ratio {m : ℝ} (hm : m<1) :
    cellCoordinate m=(1-m)*exp (-driftRemainder m/2) := by
  rw [cellCoordinate,if_pos hm,driftRemainder,
    show -(cellDrift m+2*log (1-m))/2= -cellDrift m/2-log (1-m) by ring,
    exp_sub,exp_log (sub_pos.mpr hm)]
  field_simp [(sub_pos.mpr hm).ne']

private def cellSlope (m : ℝ) := if m<1 then
  -exp (-driftRemainder m/2)*Floquet.E (sqrt m) else -exp (-driftEndpoint/2)

private theorem slope_left : Tendsto cellSlope (𝓝[<] (1:ℝ)) (𝓝 (-exp (-driftEndpoint/2))) := by
  have idlim : Tendsto (fun m : ℝ => m) (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have dom : ∀ᶠ m : ℝ in 𝓝[<] (1:ℝ), m∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT (a:=(0:ℝ)) (b:=1) zero_lt_one
  have er : Tendsto (fun m => Floquet.E (sqrt m)-1) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    apply squeeze_zero' (dom.mono fun m hm => (second_integral_error hm).1) (dom.mono fun m hm => (second_integral_error hm).2)
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub idlim).sqrt
  have e := Real.continuous_exp.continuousAt.tendsto.comp (drift_endpoint_limit.neg.div_const 2)
  have lim := e.neg.mul (er.add (tendsto_const_nhds (x:=(1:ℝ))))
  simp only [zero_add,mul_one] at lim
  apply lim.congr'
  filter_upwards [dom] with m hm
  simp [cellSlope,hm.2]

private theorem coordinate_interior {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    HasDerivAt cellCoordinate (cellSlope m) m := by
  have h := ((drift_derivative hm).neg.div_const 2).exp
  apply (h.congr_of_eventuallyEq (f₁:=cellCoordinate) ?_).congr_deriv
  · simp only [Pi.neg_apply]
    rw [cellSlope,if_pos hm.2,show exp (-cellDrift m/2)=(1-m)*exp (-driftRemainder m/2) by
      simpa [cellCoordinate,hm.2] using cell_coordinate_ratio hm.2]
    field_simp [(sub_pos.mpr hm.2).ne']
  · filter_upwards [gt_mem_nhds hm.2] with z hz
    simp [cellCoordinate,hz]

private theorem coordinate_right {m : ℝ} (hm : 1<m) : HasDerivAt cellCoordinate (cellSlope m) m := by
  have h := (((hasDerivAt_const m (1:ℝ)).sub (hasDerivAt_id' m)).mul_const (exp (-driftEndpoint/2)))
  apply (h.congr_of_eventuallyEq (f₁:=cellCoordinate) ?_).congr_deriv
  · simp [cellSlope,hm.not_gt]
  · filter_upwards [lt_mem_nhds hm] with z hz
    simp [cellCoordinate,hz.not_gt]

theorem cell_coordinate_strict :
    HasStrictDerivAt cellCoordinate (-exp (-driftEndpoint/2)) 1 := by
  have dom : ∀ᶠ m : ℝ in 𝓝[<] (1:ℝ), m∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT (a:=(0:ℝ)) (b:=1) zero_lt_one
  have idlim : Tendsto (fun m : ℝ => m) (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have left : ContinuousWithinAt cellCoordinate (Iio (1:ℝ)) 1 := by
    have e := Real.continuous_exp.continuousAt.tendsto.comp (drift_endpoint_limit.neg.div_const 2)
    have lim := ((tendsto_const_nhds (x:=(1:ℝ))).sub idlim).mul e
    simp only [sub_self,zero_mul] at lim
    change Tendsto cellCoordinate _ (𝓝 (cellCoordinate 1))
    rw [show cellCoordinate 1=0 by simp [cellCoordinate]]
    exact lim.congr' (dom.mono fun _ hm => (cell_coordinate_ratio hm.2).symm)
  have dl : HasDerivWithinAt cellCoordinate (-exp (-driftEndpoint/2)) (Iic 1) 1 :=
    hasDerivWithinAt_Iic_of_tendsto_deriv (s:=Ioo (0:ℝ) 1)
      (fun z hz => (coordinate_interior hz).differentiableAt.differentiableWithinAt)
      (left.mono Ioo_subset_Iio_self) dom (slope_left.congr' (dom.mono fun _ hm => (coordinate_interior hm).deriv.symm))
  have dr : HasDerivWithinAt cellCoordinate (-exp (-driftEndpoint/2)) (Ici 1) 1 := by
    have h := (((hasDerivAt_const (1:ℝ) (1:ℝ)).sub (hasDerivAt_id' 1)).mul_const (exp (-driftEndpoint/2))).hasDerivWithinAt (s:=Ici 1)
    apply (h.congr (f₁:=cellCoordinate) ?_ (by simp [cellCoordinate])).congr_deriv
    · simp
    · intro z hz
      simp [cellCoordinate,not_lt.mpr (show 1≤z from hz)]
  have atOne := dl.union dr
  rw [Iic_union_Ici,hasDerivWithinAt_univ] at atOne
  rw [←show cellSlope 1= -exp (-driftEndpoint/2) by simp [cellSlope]]
  apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt
  · filter_upwards [lt_mem_nhds zero_lt_one] with z hz
    rcases lt_trichotomy z 1 with h|rfl|h
    · exact coordinate_interior ⟨hz,h⟩
    · simpa [cellSlope] using atOne
    · exact coordinate_right h
  · rw [ContinuousAt,←nhdsLT_sup_nhdsGE (1:ℝ),tendsto_sup]
    refine ⟨by simpa [cellSlope] using slope_left,?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [cellSlope,not_lt.mpr (show 1≤z from hz)]
end SE2Inverse.Boundary
