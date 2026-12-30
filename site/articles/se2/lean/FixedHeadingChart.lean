import SE2Conjugate.SeparatrixGraph

noncomputable section
namespace SE2Inverse.Separatrix
open Real Set

/-- Fixed-heading rectification from physical (x,y) to signed (U,V). -/
def planeChart (W : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun x := ((x.1*W-x.2)/2,-(x.1+x.2*W)/2)
  invFun z := (2*(W*z.1-z.2)/(1+W^2), -2*(z.1+W*z.2)/(1+W^2))
  left_inv x := by ext <;> dsimp <;> field_simp [show 1+W^2≠0 by positivity] <;> ring
  right_inv z := by ext <;> dsimp <;> field_simp [show 1+W^2≠0 by positivity] <;> ring
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' r x := by ext <;> dsimp <;> ring

def planeRegion (W : ℝ) (hw : W≠0) : Set (ℝ × ℝ) :=
  {x | height (planeChart W x).2 |W| (abs_pos.mpr hw) < |(planeChart W x).1|}

/-- The rectification is a similarity, with the normalization used for a unit ray. -/
theorem plane_chart_norm_sq (W : ℝ) (e : ℝ × ℝ) :
    (planeChart W e).1^2+(planeChart W e).2^2 =
      (1+W^2)*(e.1^2+e.2^2)/4 := by
  dsimp [planeChart]
  ring

theorem plane_chart_unit (W : ℝ) (e : ℝ × ℝ) (unit : e.1^2+e.2^2=1) :
    (planeChart W e).1^2+(planeChart W e).2^2=(1+W^2)/4 := by
  rw [plane_chart_norm_sq,unit,mul_one]

end SE2Inverse.Separatrix
