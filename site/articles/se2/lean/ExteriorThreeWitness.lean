import SE2Conjugate.ExteriorThreeGap
import SE2Conjugate.WindingReconstruction
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

def witnessK : ℝ := sqrt (9999/10000)
def witnessAlpha : ℝ := 29/20
def witnessP := 2*K witnessK+firstIntegral witnessK witnessAlpha
def witnessEta := arccos (3*speed witnessK witnessAlpha/(4*witnessK*sin witnessAlpha))
def witnessPhase := firstIntegral witnessK witnessEta-witnessP

private theorem k_mem : witnessK∈Ioo (0:ℝ) 1 := by
  constructor
  · exact sqrt_pos.mpr (by norm_num)
  · dsimp [witnessK];rw [sqrt_lt' (by norm_num : (0:ℝ)<1)];norm_num

private theorem alpha_mem : witnessAlpha∈Ioo (0:ℝ) (π/2) :=
  ⟨by norm_num [witnessAlpha],by dsimp [witnessAlpha];linarith [pi_gt_three]⟩

theorem exterior_witness_angle :
    witnessEta∈Ioo (0:ℝ) (π/2) ∧ cos witnessEta=3*speed witnessK witnessAlpha/(4*witnessK*sin witnessAlpha) := by
  let k := witnessK
  let a := witnessAlpha
  have sp : 0<sin a := sin_pos_of_pos_of_lt_pi alpha_mem.1 (by linarith [alpha_mem.2,pi_pos] : a<π)
  have dp := speed_pos k k_mem.1 k_mem.2 a
  have kp : 0<k := k_mem.1
  have ds := speed_sq k a k_mem.1 k_mem.2
  have kk : k^2=9999/10000 := sq_sqrt (by norm_num)
  have base := mul_le_sin alpha_mem.1.le alpha_mem.2.le
  have pilt := pi_lt_d2
  have sa : 4/5<sin a := by
    have H : 2*witnessAlpha≤sin a*π := (div_le_iff₀ pi_pos).mp (by simpa only [div_mul_eq_mul_div] using base)
    dsimp [witnessAlpha] at H
    nlinarith only [H,mul_le_mul_of_nonneg_left pilt.le sp.le]
  have rs : 9/25<(k*sin a)^2 := by rw [mul_pow,kk];nlinarith [sq_nonneg (sin a-4/5),sa]
  have four : 0<4*k*sin a := by positivity
  have pos : 0<3*speed k a/(4*k*sin a) := by positivity
  have small : 3*speed k a/(4*k*sin a)<1 := by
    apply (div_lt_one four).mpr
    apply (sq_lt_sq₀ (by positivity) four.le).mp
    rw [mul_pow] at rs
    nlinarith only [ds,rs]
  exact ⟨⟨arccos_pos.mpr small,arccos_lt_pi_div_two.mpr pos⟩,cos_arccos (by linarith) small.le⟩

/-- The witness has exactly the printed quarter-period placement, independent
of evaluating K or the incomplete elliptic integral numerically. -/
theorem exterior_witness_period :
    4*witnessK*K witnessK<2*witnessK*witnessP ∧ 2*witnessK*witnessP<6*witnessK*K witnessK ∧
    (core witnessK k_mem.1 k_mem.2).periodCount (2*witnessK*witnessP)=1 := by
  let k := witnessK
  have mono := firstIntegral_strictMono k k_mem.1 k_mem.2
  have low := mono alpha_mem.1
  rw [firstIntegral_zero] at low
  have hi := mono alpha_mem.2
  change firstIntegral k witnessAlpha<K k at hi
  have kp := K_pos k k_mem.1 k_mem.2
  have pos : 0<k := k_mem.1
  have left : 4*k*K k<2*k*witnessP := by dsimp only [witnessP];change 4*k*K k<2*k*(2*K k+_);nlinarith [mul_pos pos low]
  have right : 2*k*witnessP<6*k*K k := by dsimp only [witnessP];change 2*k*(2*K k+_)<6*k*K k;nlinarith [mul_lt_mul_of_pos_left hi pos]
  refine ⟨left,right,?_⟩
  change ⌊(2*k*witnessP)/(4*(k*K k))⌋₊=1
  have tp := left.trans_le' (show 0≤4*k*K k by positivity)
  apply (Nat.floor_eq_iff (div_nonneg tp.le (by positivity))).mpr
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr;norm_num only [Nat.cast_one,one_mul];linarith
  · apply (div_lt_iff₀ (by positivity)).mpr;norm_num only [Nat.cast_one];nlinarith [mul_pos pos kp]

/-- At the exact physical endpoint of the positive source, both horizontal
half-angle coordinates are positive and the heading parameter is exactly 3/4. -/
theorem exterior_witness_target :
    let J := core witnessK k_mem.1 k_mem.2
    let T := J.halfAngleTarget 1 witnessPhase (2*witnessK*witnessP)
    0<T.1.1 ∧ 0<T.1.2 ∧ T.2=3/4 := by
  intro J T
  let k := witnessK
  let A := witnessAlpha+π
  have P : firstIntegral k A=witnessP := by rw [Winding.integral_half_shift k_mem];dsimp [witnessP,k];ring
  have target : T=Umbilic.geometricTarget k A witnessEta := by
    rw [Umbilic.geometricTarget,dif_pos k_mem];simp only [P];rfl
  rw [target,Umbilic.geometric_target_components k_mem]
  have pp : 0<firstIntegral k A := by
    have p := exterior_witness_period.1
    have kp : 0<witnessK := k_mem.1
    have pos := K_pos witnessK kp k_mem.2
    rw [P];by_contra! h;nlinarith [mul_nonpos_of_nonneg_of_nonpos kp.le h,mul_pos kp pos]
  have Q := J.toJacobiInit.q_pos pp
  change 0<firstIntegral k A-secondIntegral k (amplitude k k_mem.1 k_mem.2 (firstIntegral k A)) at Q
  rw [amplitude_integral] at Q
  have sa := sin_pos_of_pos_of_lt_pi alpha_mem.1 (by linarith [alpha_mem.2,pi_pos])
  have ca := cos_pos_of_mem_Ioo (show witnessAlpha∈Ioo (-(π/2)) (π/2) from ⟨by linarith [alpha_mem.1,pi_pos],alpha_mem.2⟩)
  have eta := exterior_witness_angle
  have sine := sin_pos_of_pos_of_lt_pi eta.1.1 (by linarith [eta.1.2,pi_pos])
  have dp := speed_pos k k_mem.1 k_mem.2 A
  have dn := speed_pos k k_mem.1 k_mem.2 witnessEta
  have same : speed k A=speed k witnessAlpha := by simp [A,speed]
  have sn : sin A= -sin witnessAlpha := sin_add_pi _
  have cs : cos A= -cos witnessAlpha := cos_add_pi _
  have kp : 0<k := k_mem.1
  dsimp only
  constructor
  · exact div_pos (mul_pos Q dn) dp
  constructor
  · rw [sn,cs]; apply div_pos _ dp
    apply mul_pos _ sine;apply mul_pos kp
    nlinarith [mul_pos ca Q,mul_pos dp sa]
  · rw [sn,same,eta.2];change -k*(-sin witnessAlpha)*(3*speed k witnessAlpha/(4*k*sin witnessAlpha))/speed k witnessAlpha=3/4
    field_simp [kp.ne',sa.ne',(speed_pos k k_mem.1 k_mem.2 witnessAlpha).ne']
end JacobiConcrete.HalfTurn
