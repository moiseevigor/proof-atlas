import SE2Conjugate.NineSourceCoordinates

noncomputable section
namespace SE2Inverse.PairOrder
open Real Set NineSource

def sigma (u V a : ℝ) := a^2*(u^2+(V-a)^2)/(u^2*a^2+(V-a)^2)
def targetDrift (u V w a : ℝ) := sqrt (u^2+(V-a)^2)/sqrt (1+w^2)

/-- The complement separates two monotone factors on each signed arc. -/
theorem signed_sigma_complement {u V a : ℝ} (gap : V-a ≠ 0) :
    1-sigma u V a = (1-a^2)/(1+(u*a/(V-a))^2) := by
  have den : 0 < u^2*a^2+(V-a)^2 := by positivity
  unfold sigma
  field_simp [gap,den.ne']; ring

private theorem signed_gap {V s x : ℝ} (v : 1<V) (hs : s^2=1) (hx : x∈Ioo 0 1) :
    0 < V-s*x := by
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;> linarith [hx.1,hx.2]

theorem signed_sigma_rises {u V s x y : ℝ} (hu : 0<u) (v : 1<V) (hs : s^2=1)
    (hx : x∈Ioo 0 1) (hy : y∈Ioo 0 1) (xy : x<y) :
    sigma u V (s*x) < sigma u V (s*y) := by
  have gx := signed_gap v hs hx
  have gy := signed_gap v hs hy
  have ratio : u*x/(V-s*x) < u*y/(V-s*y) := by
    apply (div_lt_div_iff₀ gx gy).mpr
    nlinarith only [mul_pos (mul_pos hu (show 0<V by linarith)) (sub_pos.mpr xy)]
  have nonneg : 0 ≤ u*x/(V-s*x) := (div_pos (mul_pos hu hx.1) gx).le
  have denom : 1+(u*(s*x)/(V-s*x))^2 ≤ 1+(u*(s*y)/(V-s*y))^2 := by
    have H := sq_lt_sq' (by linarith : -(u*y/(V-s*y)) < u*x/(V-s*x)) ratio
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp [neg_div] at H ⊢ <;> linarith
  have xx : (s*x)^2=x^2 := by rw [mul_pow,hs,one_mul]
  have yy : (s*y)^2=y^2 := by rw [mul_pow,hs,one_mul]
  have num : 1-y^2<1-x^2 := by nlinarith [mul_pos (sub_pos.mpr xy) (show 0<y+x by linarith [hx.1,hy.1])]
  have positive : 0 < 1+(u*(s*x)/(V-s*x))^2 := by positivity
  have yn : 0 ≤ 1-y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2.le) (show 0≤1+y by linarith [hy.1])]
  have comp := (div_le_div_of_nonneg_left yn positive denom).trans_lt
    (div_lt_div_of_pos_right num positive)
  have A := signed_sigma_complement (u:=u) gx.ne'
  have B := signed_sigma_complement (u:=u) gy.ne'
  rw [xx] at A; rw [yy] at B; linarith

theorem sigma_in_unit {u V a : ℝ} (v : 1<V) (ha : |a|<1) (hn : a≠0) :
    sigma u V a ∈ Ioo 0 1 := by
  have gap : 0 < V-a := by linarith [(abs_lt.mp ha).2]
  have num : 0 < 1-a^2 := by
    obtain ⟨lo,hi⟩ := abs_lt.mp ha
    nlinarith [mul_pos (sub_pos.mpr hi) (show 0<1+a by linarith)]
  have comp := signed_sigma_complement (u:=u) gap.ne'
  refine ⟨?_,by linarith [div_pos num (show 0 < 1+(u*a/(V-a))^2 by positivity)]⟩
  unfold sigma; positivity

theorem full_angle_rises {u V a b : ℝ} (hu : 0<u) (v : 1<V) (ha : |a|<1)
    (hb : |b|<1) (ab : a<b) (side : 0<a ∨ b<0) :
    sourceAngle a (sigma u V a) < sourceAngle b (sigma u V b) := by
  have inc {x y : ℝ} (hx : x∈Ioo 0 1) (hy : y∈Ioo 0 1) (xy : x<y) :
      arcsin (sqrt x)<arcsin (sqrt y) := by
    apply strictMonoOn_arcsin _ _ (sqrt_lt_sqrt hx.1.le xy)
    all_goals constructor <;> first | linarith [sqrt_nonneg x,sqrt_nonneg y] |
      exact (Real.sqrt_le_one.mpr (by first | exact hx.2.le | exact hy.2.le))
  rcases side with pos | neg
  · have bp := pos.trans ab
    have up := signed_sigma_rises hu v (s:=(1:ℝ)) (by norm_num)
      ⟨pos,(abs_lt.mp ha).2⟩ ⟨bp,(abs_lt.mp hb).2⟩ ab
    simp only [one_mul] at up
    simpa [sourceAngle,pos,bp] using inc (sigma_in_unit v ha pos.ne') (sigma_in_unit v hb bp.ne') up
  · have an := ab.trans neg
    have down := signed_sigma_rises hu v (s:=(-1:ℝ)) (by norm_num)
      (x:=-b) (y:=-a) ⟨by linarith, by linarith [(abs_lt.mp hb).1]⟩
      ⟨by linarith,by linarith [(abs_lt.mp ha).1]⟩ (by linarith)
    simp only [neg_one_mul,neg_neg] at down
    have H := inc (sigma_in_unit v hb neg.ne) (sigma_in_unit v ha an.ne) down
    simp [sourceAngle,an.not_gt,neg.not_gt]; linarith

theorem target_drift_falls {u V w a b : ℝ} (v : 1<V) (hb : |b|<1) (ab : a<b) :
    targetDrift u V w b < targetDrift u V w a := by
  have gap : 0<V-b := by linarith [(abs_lt.mp hb).2]
  apply div_lt_div_of_pos_right _ (sqrt_pos.mpr (by positivity))
  apply sqrt_lt_sqrt (by positivity)
  nlinarith [mul_pos (sub_pos.mpr ab) (show 0 < (V-a)+(V-b) by linarith)]

end SE2Inverse.PairOrder
