import SE2Conjugate.ExteriorRayThreshold
import SE2Conjugate.ExteriorRayGap

namespace SE2Inverse.Separatrix
open Real

/-- Strict height comparison at the physical exterior ray for either heading sign. -/
theorem exterior_target_below_height {α θ R : ℝ} (ha : |α| < π/2) (ht : |θ| < π)
    (exterior : π/2 < |α-θ|) :
    let h := θ/2
    let u := cos (α-h)/(2*cos h)
    let v := -sin (α-h)/(2*cos h)
    let W := tan h
    let z := planeChart W (R*sin α,-R*cos α)
    |W|/(|W*v|-|u|)≤R → ∃ hw : W≠0, |z.1| < height z.2 |W| (abs_pos.mpr hw) := by
  intro h u v W z large
  have gap := exterior_angle_gap ha ht exterior
  change 0 < |W*v|-|u| at gap
  have hw : W≠0 := by
    intro hz
    simp [hz] at gap
    exact (abs_nonneg u).not_gt gap
  have ht' := abs_lt.mp ht
  have hc : 0 < cos h := cos_pos_of_mem_Ioo ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
  have chart : z=(R*u,R*v) := by
    ext <;> dsimp only [z,W,u,v,planeChart,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk]
        <;> simp only [tan_eq_sin_div_cos,cos_sub,sin_sub] <;> field_simp [hc.ne'] <;> ring
  rw [chart]
  exact ⟨hw, exterior_ray_below_height hw gap large⟩

end SE2Inverse.Separatrix
