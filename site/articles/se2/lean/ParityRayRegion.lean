import SE2Conjugate.RotatingImageChart
import Mathlib.Analysis.SpecialFunctions.Artanh

noncomputable section
namespace JacobiConcrete
open Set Real SE2Inverse.Separatrix

/-- Apply the half-angle chart to x=R sin α, y=-R cos α, θ=2α. -/
def rayTarget (α R : ℝ) : (ℝ × ℝ) × ℝ :=
  let x := R*sin α
  let y := -(R*cos α)
  let W := tan α
  ((-(y-x*W)/2,-(x+y*W)/2),W)

theorem ray_target_coordinates {α : ℝ} (hc : cos α≠0) (R : ℝ) :
    rayTarget α R=((R/(2*cos α),0),tan α) := by
  unfold rayTarget
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change -(-(R*cos α)-R*sin α*tan α)/2=_
    rw [tan_eq_sin_div_cos];field_simp;linear_combination R*(sin_sq_add_cos_sq α)
  · change -(R*sin α+(-(R*cos α))*tan α)/2=0
    rw [tan_eq_sin_div_cos];field_simp;ring

theorem ray_graph_height {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    height 0 (tan α) (tan_pos_of_pos_of_lt_pi_div_two ha.1 ha.2)=(artanh (sin α)-sin α)/cos α := by
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp := cos_pos_of_mem_Ioo (show α∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  have sl : sin α<1 := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2).trans_eq sin_pi_div_two
  have B : sin α∈Ioo (-1:ℝ) 1 := ⟨by linarith,sl⟩
  have rt : sqrt (1-sin α^2)=cos α := by
    rw [show 1-sin α^2=cos α^2 by linarith [sin_sq_add_cos_sq α],sqrt_sq cp.le]
  have sh := sinh_artanh B
  have ch := cosh_artanh B
  rw [rt,← tan_eq_sin_div_cos] at sh
  rw [rt] at ch
  have tp := tan_pos_of_pos_of_lt_pi_div_two ha.1 ha.2
  have P := (graph_root_unique 0 tp).choose_spec.2 (artanh (sin α))
    ⟨artanh_pos ⟨sp,sl⟩,by simp [level,sh,tp.ne']⟩
  unfold height profile
  rw [show parameter 0 (tan α) tp=artanh (sin α) from P.symm,sh,ch]
  field_simp [tp.ne',cp.ne']
  rw [tan_eq_sin_div_cos];field_simp

/-- The four sign choices place the reflected ray targets in the corresponding
strict components as soon as the radius exceeds the separatrix value. -/
theorem signed_ray_in_region {α R : ℝ} (ha : α∈Ioo 0 (π/2))
    (aboveRadius : 2*(artanh (sin α)-sin α)<R) (a b : Bool) :
    rayTarget (multiplier b*α) (multiplier a*R) ∈ strictRegion (multiplier a) (multiplier b) := by
  let A := multiplier b*α
  let r := multiplier a*R
  have cp := cos_pos_of_mem_Ioo (show α∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  have tp := tan_pos_of_pos_of_lt_pi_div_two ha.1 ha.2
  have above : height 0 (tan α) tp<R/(2*cos α) := by
    rw [ray_graph_height ha]
    rw [div_lt_div_iff₀ cp (by positivity)]
    nlinarith only [mul_pos (sub_pos.mpr aboveRadius) cp]
  have ca : cos A=cos α := by cases b <;> simp [A,multiplier]
  have ta : multiplier b*tan A=tan α := by cases b <;> simp [A,multiplier]
  have ra : multiplier a*(r/(2*cos A))=R/(2*cos α) := by rw [ca];cases a <;> simp [r,multiplier,neg_div]
  change rayTarget A r ∈ _
  rw [ray_target_coordinates (ca.trans_ne cp.ne') r]
  change 0<multiplier b*tan A ∧ heightAt (0,multiplier b*tan A)<multiplier a*(r/(2*cos A))
  rw [ta,ra]
  exact ⟨tp,by simpa [heightAt,rootAt,height,tp] using above⟩
end JacobiConcrete
