import SE2Conjugate.ProjectionPhase
import SE2Conjugate.UmbilicGeometry
import SE2Conjugate.UmbilicCoordinates

noncomputable section
namespace JacobiConcrete.ProjectionPhase
open Real Set
open scoped Topology ContDiff
abbrev Source := (ℝ × ℝ) × ℝ

def chartU (z : Source) := (Umbilic.geometricTarget z.1.2 z.1.1 z.2).1.1
def chartV (z : Source) := (Umbilic.geometricTarget z.1.2 z.1.1 z.2).1.2
def chartJ (z : Source) :=
  if hk : z.1.2 ∈ Ioo (0:ℝ) 1 then constraint z.1.2 hk z.1.1 z.2 else 0

private def polynomial (k p e s c d S C : ℝ) : ℝ :=
  (1-k^2)*s*(c*d*(p-2*e)+s*(d^2+e*(p-e)))*S^2 +
    (c*(e-p)-d*s)*(c*e-d*s)*C^2

private theorem constraint_formula (k : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) (A B : ℝ) :
    constraint k hk A B = polynomial k (firstIntegral k A) (secondIntegral k A)
      (sin A) (cos A) (speed k A) (sin B) (cos B) := by
  rw [constraint_eq]
  let p := firstIntegral k A
  let t := amplitude k hk.1 hk.2 p
  change (1-k^2)*sin t*(cos t*speed k t*(p-2*secondIntegral k t)+sin t*
      (speed k t^2+secondIntegral k t*(p-secondIntegral k t)))*sin B^2 +
      (cos t*(secondIntegral k t-p)-speed k t*sin t)*
      (cos t*secondIntegral k t-speed k t*sin t)*cos B^2 = _
  rw [show t = A from amplitude_integral k hk.1 hk.2 A]
  rfl

theorem physical_chart_smooth {z : Source} (hk : z.1.2 ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ 1 chartU z ∧ ContDiffAt ℝ 1 chartV z ∧ ContDiffAt ℝ 1 chartJ z := by
  let pair := fun w : Source => (w.1.2,w.1.1)
  have cp : ContDiffAt ℝ 1 pair z := by dsimp [pair]; fun_prop
  obtain ⟨F,E⟩ := incomplete_integrals_smooth (z:=pair z) hk
  have f : ContDiffAt ℝ 1 (fun w : Source => firstIntegral w.1.2 w.1.1) z :=
    (F.of_le (by simp)).comp z cp
  have e : ContDiffAt ℝ 1 (fun w : Source => secondIntegral w.1.2 w.1.1) z :=
    (E.of_le (by simp)).comp z cp
  have rA := (radicand_pos _ hk.1 hk.2 z.1.1).ne'
  have rB := (radicand_pos _ hk.1 hk.2 z.2).ne'
  have den := (speed_pos _ hk.1 hk.2 z.1.1).ne'
  have sa : ContDiffAt ℝ 1 (fun w : Source => speed w.1.2 w.1.1) z := by
    unfold speed; fun_prop (disch := assumption)
  have sb : ContDiffAt ℝ 1 (fun w : Source => speed w.1.2 w.2) z := by
    unfold speed; fun_prop (disch := assumption)
  have modNear : ∀ᶠ w : Source in 𝓝 z, w.1.2 ∈ Ioo (0:ℝ) 1 :=
    (continuous_snd.comp continuous_fst).continuousAt (Ioo_mem_nhds hk.1 hk.2)
  constructor
  · have u : ContDiffAt ℝ 1 (fun w : Source =>
        (firstIntegral w.1.2 w.1.1-secondIntegral w.1.2 w.1.1)*speed w.1.2 w.2/speed w.1.2 w.1.1) z := by
      fun_prop (disch := assumption)
    apply u.congr_of_eventuallyEq
    filter_upwards [modNear] with w hw
    exact congrArg (fun t : (ℝ×ℝ)×ℝ => t.1.1) (Umbilic.geometric_target_components hw _ _)
  constructor
  · have v := Umbilic.physicalV_smooth (y:=![z.1.1,z.2,z.1.2]) hk
    have trip : ContDiffAt ℝ 1 (fun w : Source => (![w.1.1,w.2,w.1.2] : Fin 3 → ℝ)) z := by
      apply contDiffAt_pi.mpr
      intro i
      fin_cases i <;> dsimp <;> fun_prop
    have v1 : ContDiffAt ℝ 1 Umbilic.physicalV ![z.1.1,z.2,z.1.2] := v.of_le (by simp)
    have H := v1.comp z trip
    exact H
  · have j : ContDiffAt ℝ 1 (fun w : Source => polynomial w.1.2 (firstIntegral w.1.2 w.1.1)
        (secondIntegral w.1.2 w.1.1) (sin w.1.1) (cos w.1.1) (speed w.1.2 w.1.1)
        (sin w.2) (cos w.2)) z := by unfold polynomial; fun_prop
    apply j.congr_of_eventuallyEq
    filter_upwards [modNear] with w hw
    rw [chartJ,dif_pos hw,constraint_formula]
end JacobiConcrete.ProjectionPhase
