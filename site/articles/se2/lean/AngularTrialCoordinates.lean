import SE2Conjugate.AngularTrialFactors
import SE2Conjugate.AngularThresholdMinimum
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology SE2Inverse.PairOrder

def trialAngle (e : ℝ) := arccos (sqrt e)
def trialMod (e : ℝ) := 1-e^2
def angularTrialPoint (e : ℝ) := (trialMod e,trialAngle e)

theorem angular_trial_angles {e : ℝ} (he : e∈Ioo (0:ℝ) 1) :
    trialAngle e ∈ Ioo (0:ℝ) (π/2) ∧ cos (trialAngle e)=sqrt e ∧
    sin (trialAngle e)=sqrt (1-e) ∧ trialMod e∈Ioo (0:ℝ) 1 := by
  have E := sqrt_pos.mpr he.1
  have L : sqrt e<1 := by simpa using sqrt_lt_sqrt he.1.le he.2
  exact ⟨⟨arccos_pos.mpr L,arccos_lt_pi_div_two.mpr E⟩,
    cos_arccos (by linarith) L.le,by rw [trialAngle,sin_arccos,sq_sqrt he.1.le],
    ⟨by dsimp [trialMod];nlinarith [mul_pos (sub_pos.mpr he.2) (add_pos he.1 zero_lt_one)],sub_lt_self _ (sq_pos_of_pos he.1)⟩⟩

theorem angular_trial_domain {w : ℝ} (hw : 0<w) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), angularTrialPoint e∈angularDomain w ∧ 0<trialDen w e := by
  let h := w^2/(1+w^2)
  have hl : h<1 := (div_lt_one (by positivity : 0<1+w^2)).mpr (by linarith)
  have hp : 0<h := div_pos (sq_pos_of_pos hw) (by positivity)
  have Dc : Continuous (trialDen w) := by unfold trialDen trialX trialU;fun_prop
  have Xc : Continuous trialX := by unfold trialX;fun_prop
  have D0 : 0<trialDen w 0 := by simp [trialDen,trialX]
  have X0 : h<trialX 0 := by simpa [trialX] using hl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,nhdsWithin_le_nhds (Dc.continuousAt.eventually (lt_mem_nhds D0)),
    nhdsWithin_le_nhds (Xc.continuousAt.eventually (lt_mem_nhds X0))] with e he de xe
  obtain ⟨ha,_,sa,hm⟩ := angular_trial_angles he
  have sx : (sin (trialAngle e))^2=1-e := sa ▸ sq_sqrt (sub_pos.mpr he.2).le
  have f : h<trialMod e := xe.trans_le (mul_le_of_le_one_right hm.1.le (show 1-e≤1 by linarith [he.1]))
  have lt : h/trialMod e < sin (trialAngle e)^2 := (div_lt_iff₀ hm.1).mpr (by simpa only [sx,mul_comm,trialX,trialMod] using xe)
  have sp : 0<sin (trialAngle e) := sa ▸ sqrt_pos.mpr (sub_pos.mpr he.2)
  exact ⟨⟨f,hm.2,(arcsin_lt_iff_lt_sin' ⟨by linarith [ha.1,pi_pos],ha.2.le⟩).mpr ((sqrt_lt' sp).mpr lt),ha.2⟩,de⟩
end JacobiConcrete.HalfTurn
