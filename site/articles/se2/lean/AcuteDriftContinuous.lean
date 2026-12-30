import SE2Conjugate.AcuteDriftOrder
import SE2Conjugate.Modulus

noncomputable section
namespace SE2Inverse.AcuteDrift
open Real Set Filter Topology JacobiConcrete PairOrder

theorem acute_level_continuous (n : ℕ) {r m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (level n r) m := by
  have M := ComplementDrift.modulus hm
  have A : ContinuousAt (fun z => arcsin (sqrt (r/z))) m := by fun_prop (disch := exact hm.1.ne')
  have C (f : ℝ → ℝ) (hf : ContinuousAt f m) :
      ContinuousAt (fun z => arcDrift (sqrt z) (f z)) m := by
    have pair := continuous_sqrt.continuousAt.prodMk hf
    exact ((firstIntegral_joint_continuousAt _ _ M.1 M.2).comp (f:=fun z => (sqrt z,f z)) pair).sub
      (secondIntegral_joint_continuous.continuousAt.comp (f:=fun z => (sqrt z,f z)) pair)
  exact (continuous_sqrt.continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
    ((continuousAt_const.mul (C _ continuousAt_const)).add (C _ A))

end SE2Inverse.AcuteDrift
