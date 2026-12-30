import SE2Conjugate.DilationLimit

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

def limitingModulus (r β w x : ℝ) :=
  (r^2*x^2+r^2*w^2+β^2+β^2*w^2/x^2)/(1+w^2)
def thresholdModulus (r β w : ℝ) := (β+w*r)^2/(1+w^2)
def dilationCoordinate (b x : ℝ) := x-b/x

theorem dilation_square {r β w x : ℝ} (hr : 0<r) (hx : 0<x) :
    limitingModulus r β w x-thresholdModulus r β w =
    r^2*(dilationCoordinate (β*w/r) x)^2/(1+w^2) := by
  unfold limitingModulus thresholdModulus dilationCoordinate
  field_simp [hr.ne',hx.ne',show 1+w^2≠0 by positivity]; ring

theorem dilation_quadratic {r β w x m : ℝ} (hx : 0<x) :
    limitingModulus r β w x=m ↔
      r^2*(x^2)^2+(r^2*w^2+β^2-(1+w^2)*m)*x^2+β^2*w^2=0 := by
  unfold limitingModulus
  rw [div_eq_iff (show 1+w^2≠0 by positivity)]
  constructor
  · intro h; field_simp [hx.ne'] at h; linear_combination h
  · intro h; field_simp [hx.ne']; linear_combination h

/-- The limiting modulus comes from substituting zero inverse scale in the
source formula and normalizing the two base coordinates by their radius. -/
theorem dilation_zero_scale {U V w x : ℝ} (hu : 0<U) (hv : 0<V) (hx : 0<x) :
    let R := sqrt (U^2+V^2)
    let σ := x^2*(U^2+V^2)/(U^2*x^2+V^2)
    (x^2+w^2)/((1+w^2)*σ)=limitingModulus (U/R) (V/R) w x ∧
    (U/R)^2+(V/R)^2=1 := by
  intro R σ
  have rs : R^2=U^2+V^2 := sq_sqrt (by positivity)
  have rp : 0<R := sqrt_pos.mpr (by positivity)
  have uh : U^2+V^2 ≠ 0 := by positivity
  have den : U^2*x^2+V^2 ≠ 0 := by positivity
  constructor
  · unfold limitingModulus σ
    field_simp [hx.ne',rp.ne',den,uh,show 1+w^2≠0 by positivity]
    rw [rs]; ring
  · field_simp [rp.ne']; linarith only [rs]

theorem dilation_threshold_roots {r β w x : ℝ} (hr : 0<r) (hb : 0<β) (hw : 0<w)
    (hx : 0<x) :
    thresholdModulus r β w ≤ limitingModulus r β w x ∧
    (limitingModulus r β w x=thresholdModulus r β w ↔ x=sqrt (β*w/r)) := by
  let b := β*w/r
  have bp : 0<b := div_pos (mul_pos hb hw) hr
  have S := dilation_square (β:=β) (w:=w) hr hx
  have gp : 0<1+w^2 := by positivity
  have nn := div_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg (dilationCoordinate b x))) gp.le
  change limitingModulus r β w x-thresholdModulus r β w=r^2*(dilationCoordinate b x)^2/(1+w^2) at S
  refine ⟨by linarith only [S,nn],?_⟩
  have zero : limitingModulus r β w x=thresholdModulus r β w ↔ dilationCoordinate b x=0 := by
    rw [←sub_eq_zero,S,div_eq_zero_iff,mul_eq_zero]; simp [gp.ne',hr.ne']
  rw [zero]; unfold dilationCoordinate
  rw [sub_eq_zero,eq_div_iff hx.ne']
  constructor
  · intro H; change x=sqrt b; nlinarith [sq_sqrt bp.le,sqrt_pos.mpr bp]
  · rintro rfl; nlinarith only [sq_sqrt bp.le]

/-- The factorization at level one gives the entire admissible open arc.
In the source coordinate x lies between zero and one. -/
theorem dilation_limiting_arc {r β w x : ℝ} (hr : 0<r) (hb : 0<β) (hw : 0<w)
    (unit : r^2+β^2=1) (hx : x∈Ioo (0:ℝ) 1) :
    limitingModulus r β w x<1 ↔ β*w/r<x := by
  let b := β*w/r
  have bp : 0<b := div_pos (mul_pos hb hw) hr
  have eqn : (1+w^2)*x^2*(1-limitingModulus r β w x)=r^2*(1-x^2)*(x^2-b^2) := by
    unfold limitingModulus b
    field_simp [hx.1.ne',hr.ne',show 1+w^2≠0 by positivity]
    linear_combination -(1+w^2)*x^2*unit
  have pos : 0<1-x^2 := by nlinarith [hx.1,hx.2]
  have H : 0<(1+w^2)*x^2 := mul_pos (by positivity) (sq_pos_of_pos hx.1)
  have B := mul_pos (sq_pos_of_pos hr) pos
  change _ ↔ b<x
  constructor
  · intro h
    have right := (mul_pos_iff_of_pos_left B).mp (eqn ▸ mul_pos H (sub_pos.mpr h))
    nlinarith [hx.1]
  · intro h
    have right := mul_pos B (show 0<x^2-b^2 by nlinarith [hx.1])
    rw [←eqn] at right
    exact sub_pos.mp ((mul_pos_iff_of_pos_left H).mp right)

private theorem coordinate_strict {b : ℝ} (hb : 0<b) :
    StrictMonoOn (dilationCoordinate b) (Ioi 0) := by
  intro x hx y hy h
  exact sub_lt_sub h (div_lt_div_of_pos_left hb hx h)

private def inverseCoordinate (b z : ℝ) := (z+sqrt (z^2+4*b))/2

private theorem inverse_spec {b : ℝ} (hb : 0<b) (z : ℝ) :
    0 < inverseCoordinate b z ∧ dilationCoordinate b (inverseCoordinate b z)=z := by
  have rad : 0<z^2+4*b := by positivity
  have sq := sq_sqrt rad.le
  have pos := sqrt_pos.mpr rad
  have hp : 0 < inverseCoordinate b z := by unfold inverseCoordinate; nlinarith
  refine ⟨hp,?_⟩
  unfold dilationCoordinate
  field_simp [hp.ne']
  unfold inverseCoordinate; nlinarith

theorem dilation_limiting_roots {r β w m : ℝ} (hr : 0<r) (hb : 0<β) (hw : 0<w)
    (unit : r^2+β^2=1) (arc : β*w<r)
    (above : thresholdModulus r β w<m) (below : m<1) :
    let b := β*w/r
    ∃ L R : ℝ, b<L ∧ L<R ∧ R<1 ∧ L*R=b ∧
      (∀ x>0, limitingModulus r β w x=m ↔ x=L ∨ x=R) ∧
      deriv (limitingModulus r β w) L≠0 ∧ deriv (limitingModulus r β w) R≠0 := by
  intro b
  have bp : 0<b := div_pos (mul_pos hb hw) hr
  have bl : b<1 := (div_lt_one hr).mpr arc
  let g := 1+w^2
  have gp : 0<g := by positivity
  let z := sqrt ((m-thresholdModulus r β w)*g/r^2)
  have rad : 0<(m-thresholdModulus r β w)*g/r^2 := by positivity
  have zp : 0<z := sqrt_pos.mpr rad
  have zs : z^2=(m-thresholdModulus r β w)*g/r^2 := sq_sqrt rad.le
  have endpoint : limitingModulus r β w 1=1 := by
    unfold limitingModulus; field_simp [gp.ne']; linear_combination (1+w^2)*unit
  have ub : z<1-b := by
    have H := dilation_square (β:=β) (w:=w) hr zero_lt_one
    rw [endpoint] at H
    change 1-thresholdModulus r β w=r^2*(1-b/1)^2/g at H
    rw [div_one] at H
    have eq1 := (eq_div_iff gp.ne').mp H
    have eq2 := (eq_div_iff (sq_pos_of_pos hr).ne').mp zs
    have h : r^2*z^2<r^2*(1-b)^2 := by nlinarith [mul_pos (sub_pos.mpr below) gp]
    have := (mul_lt_mul_iff_right₀ (sq_pos_of_pos hr)).mp h
    nlinarith
  let L := inverseCoordinate b (-z)
  let R := inverseCoordinate b z
  obtain ⟨lp,leq⟩ := inverse_spec bp (-z)
  obtain ⟨rp,req⟩ := inverse_spec bp z
  have mono := coordinate_strict bp
  have lpos : 0<L := lp
  have rpos : 0<R := rp
  change dilationCoordinate b L = -z at leq
  change dilationCoordinate b R = z at req
  have lo : dilationCoordinate b b=b-1 := by simp [dilationCoordinate,bp.ne']
  have hi : dilationCoordinate b 1=1-b := by simp [dilationCoordinate]
  refine ⟨L,R,(mono.lt_iff_lt bp lp).mp (by rw [lo,leq]; linarith),
    (mono.lt_iff_lt lp rp).mp (by rw [leq,req]; linarith),
    (mono.lt_iff_lt rpos (show (0:ℝ)<1 by norm_num)).mp (by rw [req,hi]; exact ub),?_,?_,?_,?_⟩
  · dsimp [L,R,inverseCoordinate]; rw [neg_sq]; nlinarith [sq_sqrt (show 0≤z^2+4*b by positivity)]
  · intro x hx
    have H := dilation_square (β:=β) (w:=w) hr hx
    change limitingModulus r β w x-thresholdModulus r β w=r^2*(dilationCoordinate b x)^2/g at H
    have equiv : limitingModulus r β w x=m ↔ (dilationCoordinate b x)^2=z^2 := by
      have e1 := (eq_div_iff gp.ne').mp H
      have e2 := (eq_div_iff (sq_pos_of_pos hr).ne').mp zs
      constructor
      · intro h; rw [h] at e1
        apply mul_left_cancel₀ (sq_pos_of_pos hr).ne'
        linarith only [e1,e2]
      · intro h; rw [h] at e1
        apply mul_right_cancel₀ gp.ne'
        linarith only [e1,e2]
    rw [equiv]
    constructor
    · intro eqn
      rcases (sq_eq_sq_iff_eq_or_eq_neg.mp eqn) with h | h
      · exact Or.inr (mono.injOn hx rp (h.trans req.symm))
      · exact Or.inl (mono.injOn hx lp (h.trans leq.symm))
    · rintro (rfl|rfl) <;> simp [leq,req]
  all_goals
    have simple (x : ℝ) (hx : 0<x) (nz : dilationCoordinate b x≠0) :
        deriv (limitingModulus r β w) x≠0 := by
      have D := (hasDerivAt_id' x).sub ((hasDerivAt_const x b).div (hasDerivAt_id' x) hx.ne')
      have rate := (((D.pow 2).const_mul (r^2)).div_const g).const_add (thresholdModulus r β w)
      have actual := rate.congr_of_eventuallyEq (f₁:=limitingModulus r β w) (by
        filter_upwards [lt_mem_nhds hx] with y hy
        have h := dilation_square (β:=β) (w:=w) hr hy
        change limitingModulus r β w y = thresholdModulus r β w + r^2*(y-b/y)^2/g
        change limitingModulus r β w y-thresholdModulus r β w=r^2*(y-b/y)^2/g at h
        linarith only [h])
      rw [actual.deriv]
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.sub_apply,Pi.div_apply]
      change r^2*(2*(x-b/x)*(1-(0*x-b*1)/x^2))/g ≠ 0
      have pp : 0<1-(0*x-b*1)/x^2 := by rw [zero_mul,zero_sub,mul_one,neg_div,sub_neg_eq_add]; positivity
      exact div_ne_zero (mul_ne_zero (sq_pos_of_pos hr).ne' (mul_ne_zero (mul_ne_zero (by norm_num) nz) pp.ne')) gp.ne'
    first | exact simple L lp (leq.trans_ne (neg_ne_zero.mpr zp.ne')) | exact simple R rp (req.trans_ne zp.ne')

end JacobiConcrete.HalfTurn
