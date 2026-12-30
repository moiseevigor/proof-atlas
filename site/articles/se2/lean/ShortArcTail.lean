import SE2Conjugate.ShortArcCurvature

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set JacobiConcrete

/-- Upper bounds for four coefficients, together with the shifted
Horner sign checks at a nonnegative threshold. -/
structure CubicTailBound (a b c d τ : ℝ) where
  u₀ : ℝ
  u₁ : ℝ
  u₂ : ℝ
  u₃ : ℝ
  bounds : a ≤ u₀ ∧ b ≤ u₁ ∧ c ≤ u₂ ∧ d ≤ u₃
  threshold : 0 ≤ τ
  constant_neg : ((u₃*τ+u₂)*τ+u₁)*τ+u₀ < 0
  linear_nonpos : (3*u₃*τ+2*u₂)*τ+u₁ ≤ 0
  quadratic_nonpos : 3*u₃*τ+u₂ ≤ 0
  cubic_nonpos : u₃ ≤ 0

/-- Shifting the upper polynomial proves strict negativity on the entire
closed tail, even when the linear and quadratic bounds are attained. -/
theorem cubic_negative_beyond {a b c d τ z : ℝ} (C : CubicTailBound a b c d τ)
    (tail : τ ≤ z) : a+b*z+c*z^2+d*z^3 < 0 := by
  have pos := C.threshold.trans tail
  have shift : 0 ≤ z-τ := sub_nonneg.mpr tail
  have upper : a+b*z+c*z^2+d*z^3 ≤ C.u₀+C.u₁*z+C.u₂*z^2+C.u₃*z^3 := by
    obtain ⟨A,B,D,E⟩ := C.bounds
    gcongr
  apply upper.trans_lt
  have lin := mul_nonpos_of_nonpos_of_nonneg C.linear_nonpos shift
  have quad := mul_nonpos_of_nonpos_of_nonneg C.quadratic_nonpos (sq_nonneg (z-τ))
  have cubic := mul_nonpos_of_nonpos_of_nonneg C.cubic_nonpos (pow_nonneg shift 3)
  linarith only [lin,quad,cubic,C.constant_neg]

/-- The interval quadratic test used to place every positive root beyond
the threshold. Bounds on individual coefficients may cross zero. -/
theorem quadratic_root_beyond {a b c al bl cl au bu cu τ z : ℝ}
    (la : al≤a) (lb : bl≤b) (lc : cl≤c) (ua : a≤au) (ub : b≤bu) (uc : c≤cu)
    (test : 0<al+min 0 bl*τ+min 0 cl*τ^2 ∨ au+max 0 bu*τ+max 0 cu*τ^2<0)
    (positive : 0≤z) (root : a+b*z+c*z^2=0) : τ<z := by
  by_contra! hz
  have sq : z^2≤τ^2 := by gcongr
  have lower {l v x y : ℝ} (le : l≤v) (xp : 0≤x) (xy : x≤y) :
      min 0 l*y≤v*x :=
    (mul_le_mul_of_nonpos_left xy (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans le) xp)
  have upper {u v x y : ℝ} (le : v≤u) (xp : 0≤x) (xy : x≤y) :
      v*x≤max 0 u*y :=
    (mul_le_mul_of_nonneg_right (le.trans (le_max_right _ _)) xp).trans
      (mul_le_mul_of_nonneg_left xy (le_max_left _ _))
  rcases test with pos | neg
  · linarith only [pos,root,la,lower lb positive hz,lower lc (sq_nonneg z) sq]
  · linarith only [neg,root,ua,upper ub positive hz,upper uc (sq_nonneg z) sq]

/-- Apply the interval certificate's shifted test to the actual curvature
at a root of the printed short-arc quadratic. -/
theorem short_arc_tail_curvature (I : Trial) {t : ℝ} (lo : -(π/2)<t/2)
    (hi : t/2<π/2) (τ : ℝ) (heading : sin I.θ≠0) (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    let N := fun q => I.slopeLevel (angleTrial I q).z
    let q := sin (t/2)*cos (t/2)
    let p := sin (t/2-I.θ)*cos (t/2-I.θ)
    let χ := T.f*T.g
    let r := (T.f+T.g)*(1-2*T.m+T.f^2+T.g^2)/(q+p)
    let g := q+T.f*r
    let h := r^2+1-2*T.m+T.f^2+χ+T.g^2
    let z := T.A/T.B
    let β := 4*Floquet.E (sqrt T.m)/Seam.cellDrift T.m
    let ω := (forwardSecondIncrement T adm-β*T.residual adm)/T.B
    let m := T.m
    let u := T.f+T.g
    let α := χ*(h+m)+m*(m-r^2)
    let δ := (2*χ+m)*g-2*m*u*r
    let ε := χ^2-m*(T.f^2+T.g^2)
    CubicTailBound (ω*α-m*(2*g+u*r))
      (ω*δ+β*α+χ*(h-m)+m*(m-u^2+r^2))
      (ω*ε+β*δ+(2*χ-m)*g+m*u*r) (β*ε+χ^2) τ →
      0<T.B → q+p≠0 → shortArcPolynomial h g χ ω β z=0 → τ≤z → deriv (deriv N) t<0 := by
  intro T N q p χ r g h z β ω m u α δ ε cert B nz root tail
  have neg : shortArcCubic m T.f T.g r g h ω β z<0 := cubic_negative_beyond cert tail
  have E := short_arc_root_curvature I lo hi heading adm nz root
  rw [E]
  have hm : 0<m := adm.2.2.2.1
  have one : 0<1-m := sub_pos.mpr adm.2.2.2.2
  have length : 0<Floquet.length (sqrt m) := (T.residual_range adm).1.trans (T.residual_range adm).2
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg B neg) (by change 0<4*m*(1-m)*Floquet.length (sqrt m);positivity)

end SE2Inverse.Trial.Chart
