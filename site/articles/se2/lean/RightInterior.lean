import SE2Conjugate.RightSecondControl

noncomputable section
namespace SE2Fold.RightFace.Interior

/-- After division by g² the fold test is a quadratic in y=g². -/
def polynomial (m x w y : ℝ) :=
  x*(1-m)*(x+4-3*w) +
  y*(1+x)*(m*w^3+5*m*w^2*x-12*m*w*x+8*m*x-w^3-3*w^2*x+6*w*x-4*x) -
  y^2*(m*x*(1-w)^2*(1+x)*(3*x+4-w))

theorem fold_quadratic {g s : ℝ} (unit : s^2=1-g^2) (m x w : ℝ) :
    -(Q (g*(1+x)) (g*(1-w)) (-g) s m) = g^2*polynomial m x w (g^2) := by
  unfold Q polynomial
  rw [unit]
  ring

theorem positive_between {m x w y z : ℝ} (hm : 0<m) (hm1 : m<1)
    (hx : 0<x) (hw1 : w<1) (hy : 0<y) (hyz : y≤z)
    (upper : 0<polynomial m x w z) : 0<polynomial m x w y := by
  have P : 0<polynomial m x w 0 := by
    simp only [polynomial,zero_mul,zero_pow (by decide : 2≠0),add_zero,sub_zero]
    exact mul_pos (mul_pos hx (sub_pos.mpr hm1)) (by linarith)
  have D : 0<m*x*(1-w)^2*(1+x)*(3*x+4-w) := by
    have := sub_pos.mpr hw1
    have : 0<3*x+4-w := by linarith
    positivity
  have E : z*polynomial m x w y = (z-y)*polynomial m x w 0+y*polynomial m x w z+
      y*z*(z-y)*(m*x*(1-w)^2*(1+x)*(3*x+4-w)) := by unfold polynomial; ring
  have hz := hy.trans_le hyz
  have gap := sub_nonneg.mpr hyz
  have H : 0<z*polynomial m x w y := by rw [E]; positivity
  exact pos_of_mul_pos_right H hz.le

/-- Stop at a zero of the smaller margin. Both constraints still hold and
at least one boundary theorem applies, even if the two faces meet. -/
theorem boundary_above {y m x w : ℝ} (hy : y<1) (hw : 0<w)
    (v : m*(1-y)^2≤1-y-4*y*w^2) (a : y*(1+x)*(1-w)≤1) :
    ∃ z, y≤z ∧ z<1 ∧ m*(1-z)^2≤1-z-4*z*w^2 ∧ z*(1+x)*(1-w)≤1 ∧
      (m*(1-z)^2=1-z-4*z*w^2 ∨ z*(1+x)*(1-w)=1) := by
  let V := fun t : ℝ => 1-t-4*t*w^2-m*(1-t)^2
  let A := fun t : ℝ => 1-t*(1+x)*(1-w)
  have c : Continuous (fun t => min (V t) (A t)) := by unfold V A; fun_prop
  have top : V 1<0 := by dsimp [V]; nlinarith [sq_pos_of_pos hw]
  have bottom : 0≤min (V y) (A y) := le_min (sub_nonneg.mpr v) (sub_nonneg.mpr a)
  obtain ⟨z,hz,zero⟩ := intermediate_value_Icc' hy.le c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (min (V 1) (A 1)) (min (V y) (A y)) from
      ⟨(min_le_left _ _).trans top.le,bottom⟩)
  change min (V z) (A z)=0 at zero
  have v0 : 0≤V z := zero ▸ min_le_left _ _
  have a0 : 0≤A z := zero ▸ min_le_right _ _
  have lt1 : z<1 := lt_of_le_of_ne hz.2 (fun eq => (eq ▸ v0).not_gt top)
  refine ⟨z,hz.1,lt1,sub_nonneg.mp v0,sub_nonneg.mp a0,?_⟩
  rcases le_total (V z) (A z) with h | h
  · rw [min_eq_left h] at zero; exact Or.inl (sub_eq_zero.mp zero).symm
  · rw [min_eq_right h] at zero; exact Or.inr (sub_eq_zero.mp zero).symm

theorem normalized_sheet_negative {g s m x w : ℝ}
    (hg : 0<g) (hg1 : g<1) (hm : 0<m) (hm1 : m<1)
    (hx : 0<x) (hw : 0<w) (hw1 : w<1) (unit : s^2=1-g^2)
    (ratio : 2*(1-m)*w<m*x) (v : m*(1-g^2)^2≤1-g^2-4*g^2*w^2)
    (prod : g^2*(1+x)*(1-w)≤1) :
    Q (g*(1+x)) (g*(1-w)) (-g) s m<0 := by
  have y0 := sq_pos_of_pos hg
  have y1 : g^2<1 := by nlinarith
  obtain ⟨z,yz,z1,V,A,face⟩ := boundary_above y1 hw v prod
  let G := Real.sqrt z
  let S := Real.sqrt (1-z)
  have z0 := y0.trans_le yz
  have G0 : 0<G := Real.sqrt_pos.mpr z0
  have G2 : G^2=z := Real.sq_sqrt z0.le
  have G1 : G<1 := by nlinarith
  have S2 : S^2=1-G^2 := G2 ▸ Real.sq_sqrt (sub_nonneg.mpr z1.le)
  have B : Q (G*(1+x)) (G*(1-w)) (-G) S m<0 := by
    rcases face with eq | eq
    · apply SecondControl.second_face_negative G0 G1 hw hw1 hm hm1 S2 (G2 ▸ eq) rfl
      · nlinarith [mul_pos G0 (sub_pos.mpr ratio)]
      · nlinarith only [A,G2,show G*(1+x)*(G*(1-w))=G^2*(1+x)*(1-w) by ring,show G^2*(1+x)*(1-w)=z*(1+x)*(1-w) by rw [G2]]
    · have eqA : G*(1+x)=1/(G*(1-w)) := by
        apply (eq_div_iff (mul_pos G0 (sub_pos.mpr hw1)).ne').mpr
        calc G*(1+x)*(G*(1-w)) = G^2*(1+x)*(1-w) := by ring
             _ = 1 := G2 ▸ eq
      rw [eqA]
      exact full_face_negative G0 G1 hw hw1 hm hm1 S2 (G2 ▸ V)
  have H := neg_pos.mpr B
  rw [fold_quadratic S2,G2] at H
  have P := positive_between hm hm1 hx hw1 y0 yz (pos_of_mul_pos_right H z0.le)
  apply neg_pos.mp
  rw [fold_quadratic unit]
  exact mul_pos y0 P
end SE2Fold.RightFace.Interior
