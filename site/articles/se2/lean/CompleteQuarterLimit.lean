import SE2Conjugate.SeamUpper

noncomputable section
namespace SE2Inverse.ComplementDrift
open Real Set Filter Topology JacobiConcrete

theorem complete_quarter_limit : Tendsto
    (fun m => K (sqrt m)-Floquet.E (sqrt m)) (𝓝[<] (1:ℝ)) atTop := by
  apply (Seam.drift_upper_limit.const_mul_atTop (show 0<(1:ℝ)/4 by norm_num)).congr
  intro m
  change 1/4*(4*(K (sqrt m)-Floquet.E (sqrt m))) = K (sqrt m)-Floquet.E (sqrt m)
  ring

end SE2Inverse.ComplementDrift
