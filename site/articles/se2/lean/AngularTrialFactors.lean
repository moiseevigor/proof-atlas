import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology

def trialU (e : ℝ) := 1+e-e^2
def trialX (e : ℝ) := (1-e^2)*(1-e)
def trialDen (w e : ℝ) := trialX e-w^2*e*trialU e
def trialNum (w e : ℝ) := e*(1-e)+w^2*trialU e
def trialG (w e : ℝ) := sqrt (trialNum w e/trialDen w e)
def trialOffset (e : ℝ) := sqrt ((1-e)*trialU e)

theorem angular_trial_rational_difference (w e : ℝ) :
    trialNum w e-w^2*trialDen w e = e*((1-e)+w^2*(2-e^2)+w^4*trialU e) := by
  unfold trialNum trialDen trialU trialX;ring

theorem angular_trial_factors_limit {w : ℝ} (hw : 0<w) :
    Tendsto trialOffset (𝓝[>] 0) (𝓝 1) ∧ Tendsto (trialG w) (𝓝[>] 0) (𝓝 w) ∧
    Tendsto (fun e => (trialG w e/w-1)/e) (𝓝[>] 0) (𝓝 ((w+w⁻¹)^2/2)) := by
  have Dc : Continuous (trialDen w) := by unfold trialDen trialX trialU;fun_prop
  have Nc : Continuous (trialNum w) := by unfold trialNum trialU;fun_prop
  have D0 : trialDen w 0=1 := by simp [trialDen,trialX]
  have N0 : trialNum w 0=w^2 := by simp [trialNum,trialU]
  have Gc : ContinuousAt (trialG w) 0 := (Nc.continuousAt.div Dc.continuousAt (D0 ▸ one_ne_zero)).sqrt
  have G0 : trialG w 0=w := by simp [trialG,D0,N0,sqrt_sq hw.le]
  have Ac : Continuous trialOffset := by unfold trialOffset trialU;fun_prop
  have A0 : trialOffset 0=1 := by simp [trialOffset,trialU]
  have Vc : Continuous (fun e : ℝ => (1-e)+w^2*(2-e^2)+w^4*trialU e) := by unfold trialU;fun_prop
  let V := fun e : ℝ => (1-e)+w^2*(2-e^2)+w^4*trialU e
  have Rc : ContinuousAt (fun e => V e/(trialDen w e*w*(trialG w e+w))) 0 :=
    Vc.continuousAt.div ((Dc.continuousAt.mul continuousAt_const).mul (Gc.add continuousAt_const))
      (by rw [D0,G0];positivity)
  have R0 : V 0/(trialDen w 0*w*(trialG w 0+w))=(w+w⁻¹)^2/2 := by
    rw [D0,G0];dsimp [V,trialU];field_simp;ring
  refine ⟨A0 ▸ Ac.continuousAt.continuousWithinAt.tendsto,by simpa only [G0] using Gc.continuousWithinAt (s:=Ioi 0) |>.tendsto,?_⟩
  apply (R0 ▸ Rc.continuousWithinAt.tendsto).congr'
  have dp : 0<trialDen w 0 := D0 ▸ zero_lt_one
  have np : 0<trialNum w 0 := N0 ▸ sq_pos_of_pos hw
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Dc.continuousAt.eventually (lt_mem_nhds dp)),
    nhdsWithin_le_nhds (Nc.continuousAt.eventually (lt_mem_nhds np))] with e (ep : 0<e) de ne
  have gp : 0<trialG w e := sqrt_pos.mpr (div_pos ne de)
  have sq : (trialG w e)^2*trialDen w e=trialNum w e := by
    rw [show (trialG w e)^2=_ from sq_sqrt (div_pos ne de).le,div_mul_cancel₀ _ de.ne']
  have diff := angular_trial_rational_difference w e
  change V e/(trialDen w e*w*(trialG w e+w))=(trialG w e/w-1)/e
  field_simp [hw.ne',ep.ne',de.ne',(add_pos gp hw).ne']
  dsimp [V]
  linear_combination sq.symm + diff.symm
end JacobiConcrete.HalfTurn
