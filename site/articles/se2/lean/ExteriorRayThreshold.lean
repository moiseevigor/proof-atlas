import SE2Conjugate.FixedHeadingPlane

namespace SE2Inverse.Separatrix
open Real

/-- The strict exterior angle puts the absolute ray slope below the heading slope. -/
theorem exterior_angle_gap {α θ : ℝ} (ha : |α| < π/2) (ht : |θ| < π)
    (exterior : π/2 < |α-θ|) :
    let h := θ/2
    let u := cos (α-h)/(2*cos h)
    let v := -sin (α-h)/(2*cos h)
    let W := tan h
    0 < |W*v|-|u| := by
  intro h u v W
  have ha' := abs_lt.mp ha
  have ht' := abs_lt.mp ht
  have hc : 0 < cos h := cos_pos_of_mem_Ioo ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
  have cb : cos (α-θ) < 0 := by
    rw [← cos_abs]
    exact cos_neg_of_pi_div_two_lt_of_lt exterior (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have prod := mul_neg_of_pos_of_neg (cos_pos_of_mem_Ioo ha') cb
  have ident : u^2-(W*v)^2=cos α*cos (α-θ)/(4*cos h^4) := by
    have mulId : cos α*cos (α-θ) =
        (cos (α-h)*cos h)^2-(sin (α-h)*sin h)^2 := by
      calc
        _ = cos ((α-h)+h)*cos ((α-h)-h) := by
          congr 2 <;> dsimp [h] <;> ring
        _ = _ := by rw [cos_add,cos_sub (α-h) h]; ring
    rw [mulId]
    dsimp only [u,v,W]
    rw [tan_eq_sin_div_cos]
    field_simp [hc.ne']
    ring
  have neg := ident.trans_lt (div_neg_of_neg_of_pos prod (by positivity))
  rw [← sq_abs u, ← sq_abs (W*v)] at neg
  nlinarith only [neg,abs_nonneg u,abs_nonneg (W*v),sq_nonneg (|W*v|-|u|)]

/-- Above the gap threshold the ray lies strictly below the separatrix graph. -/
theorem exterior_ray_no_separatrix {u v W R : ℝ} (hw : W≠0)
    (gap : 0 < |W*v|-|u|) (large : |W|/(|W*v|-|u|)<R) :
    ¬ ∃ x : Source, x.reaches (R*u) (R*v) W := by
  have w := abs_pos.mpr hw
  have r := (div_pos w gap).trans large
  have bound := (div_lt_iff₀ gap).mp large
  let p := parameter (R*v) |W| w
  have vp : |R*v|<p := (parameter_bounds (R*v) w).1
  have hp := (abs_nonneg _).trans_lt vp
  have bigger : p < p*cosh p/sinh p := by
    apply (lt_div_iff₀ (sinh_pos_iff.mpr hp)).mpr
    apply mul_lt_mul_of_pos_left _ hp
    linarith only [cosh_sub_sinh p,exp_pos (-p)]
  rintro ⟨x,hx⟩
  have eq := source_on_graph hw hx
  change |R*u|= |W| *(p*cosh p/sinh p-1) at eq
  rw [abs_mul,abs_of_pos r] at eq vp
  rw [abs_mul] at bound
  nlinarith only [eq,bound,mul_lt_mul_of_pos_left (vp.trans bigger) w]

/-- The gap term in the manuscript radius already excludes separatrix sources
at the physical ray target, for either sign of the principal heading. -/
theorem exterior_target_no_separatrix {α θ R : ℝ} (ha : |α| < π/2) (ht : |θ| < π)
    (exterior : π/2 < |α-θ|) :
    let h := θ/2
    let u := cos (α-h)/(2*cos h)
    let v := -sin (α-h)/(2*cos h)
    let W := tan h
    let z := planeChart W (R*sin α,-R*cos α)
    |W|/(|W*v|-|u|)<R → ¬ ∃ x : Source, x.reaches z.1 z.2 W := by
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
  exact exterior_ray_no_separatrix hw gap large

end SE2Inverse.Separatrix
