import SE2Conjugate.AcuteDriftOrder
import SE2Conjugate.SeamUpper

noncomputable section
namespace SE2Inverse.AcuteDrift
open Real Set Filter Topology JacobiConcrete PairOrder

/-- Without a full period, the upper endpoint is finite and explicit. -/
theorem acute_zero_limit {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    Tendsto (level 0 r) (𝓝[<] (1:ℝ)) (𝓝 (sqrt (1-r)*(artanh (sqrt r)-sqrt r))) := by
  have sq := ComplementDrift.modulus hr
  have w := continuous_sqrt.continuousAt.comp
    (continuousAt_id.sub (continuousAt_const (y:=r)) : ContinuousAt (fun z : ℝ => z-r) 1)
  apply ((w.continuousWithinAt (s:=Iio 1) |>.tendsto).mul (Seam.short_upper_value sq.1 sq.2)).congr'
  filter_upwards [Ioo_mem_nhdsLT hr.2] with m hm
  have eqn := acute_integral_eq hr.1 hm
  have id : Seam.shortIntegral (sqrt r) m = WeightedDrift.drift r m := by
    unfold WeightedDrift.drift Seam.shortIntegral Seam.shortDensity
    simp only [mul_comm (sqrt (m-_))]
  simp only [level,periodDrift,Nat.cast_zero,mul_zero,zero_mul,zero_add,arcDrift]
  exact congrArg (sqrt (m-r)*·) (id.trans eqn)

end SE2Inverse.AcuteDrift
