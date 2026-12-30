import SE2Conjugate.ChartModulus
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete
open scoped Topology

/-- u and v are the squared initial and terminal sines on the limiting ray. -/
def modulus (u v B : ℝ) := (B^2+2*(u+v)+(v-u)^2/B^2)/4
def height (u v B : ℝ) := 1/Seam.cellDrift (modulus u v B)

theorem ray_level_quadratic {u v B t : ℝ} (hb : B≠0) :
    modulus u v B=t ↔ (B^2)^2-(4*t-2*(u+v))*B^2+(v-u)^2=0 := by
  unfold modulus
  constructor <;> intro H <;> field_simp [hb] at * <;> linarith

theorem ray_square_deficit {u v B : ℝ} (hb : B≠0) :
    modulus u v B-max u v=(B^2-|v-u|)^2/(4*B^2) := by
  unfold modulus
  rcases le_total u v with h|h
  · rw [max_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    field_simp [hb];ring
  · rw [max_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    field_simp [hb];ring

theorem ray_floor {u v B : ℝ} (hb : B≠0) :
    max u v≤modulus u v B ∧ (modulus u v B=max u v ↔ B^2=|v-u|) := by
  have E := ray_square_deficit (u:=u) (v:=v) hb
  have D : 0<4*B^2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hb)
  refine ⟨sub_nonneg.mp (E ▸ div_nonneg (sq_nonneg _) D.le),?_⟩
  rw [←sub_eq_zero,E,div_eq_zero_iff]
  simp [D.ne',sub_eq_zero]

/-- For excess e above the minimum, this factorization gives both radii on either side. -/
theorem ray_radii {u v B e : ℝ} (hb : B≠0) (he : 0≤e) :
    modulus u v B=max u v+e ↔
      |B|=√(|v-u|+e)-√e ∨ |B|=√(|v-u|+e)+√e := by
  let r := √(|v-u|+e)
  let s := √e
  have rr : r^2=|v-u|+e := sq_sqrt (by positivity)
  have ss : s^2=e := sq_sqrt he
  have rs : s≤r := sqrt_le_sqrt (by linarith [abs_nonneg (v-u)])
  have sq : |B|^2=B^2 := sq_abs B
  have F : (B^2-|v-u|)^2-4*B^2*e=(|B|^2-(r-s)^2)*(|B|^2-(r+s)^2) := by
    rw [sq,show |v-u|=r^2-s^2 by linarith]
    rw [←ss];ring
  have D := ray_square_deficit (u:=u) (v:=v) hb
  have nz : 4*B^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  have H : modulus u v B=max u v+e ↔ (B^2-|v-u|)^2-4*B^2*e=0 := by
    rw [←sub_eq_zero,sub_add_eq_sub_sub,D,sub_eq_zero,div_eq_iff nz]
    constructor <;> intro h <;> linarith
  rw [H,F,mul_eq_zero]
  have aa := abs_nonneg B
  have sum : 0≤r+s := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  constructor
  · rintro (h|h)
    · exact Or.inl ((sq_eq_sq₀ aa (sub_nonneg.mpr rs)).mp (sub_eq_zero.mp h))
    · exact Or.inr ((sq_eq_sq₀ aa sum).mp (sub_eq_zero.mp h))
  · rintro (h|h)
    · exact Or.inl (sub_eq_zero.mpr (congrArg (·^2) h))
    · exact Or.inr (sub_eq_zero.mpr (congrArg (·^2) h))

def modulusSlope (u v B : ℝ) := B/2-(v-u)^2/(2*B^3)
theorem ray_first_derivative (u v : ℝ) {B : ℝ} (hb : B≠0) :
    HasDerivAt (modulus u v) (modulusSlope u v B) B := by
  have d := ((((hasDerivAt_id' B).pow 2).add_const (2*(u+v))).add
    ((hasDerivAt_const B ((v-u)^2)).div ((hasDerivAt_id' B).pow 2) (pow_ne_zero 2 hb))).div_const 4
  apply d.congr_deriv
  unfold modulusSlope;simp only [Pi.pow_apply];field_simp [hb];ring

theorem ray_second_derivative (u v : ℝ) {B : ℝ} (hb : B≠0) :
    HasDerivAt (deriv (modulus u v)) (1/2+3*(v-u)^2/(2*B^4)) B := by
  have E : deriv (modulus u v) =ᶠ[𝓝 B] modulusSlope u v :=
    (eventually_ne_nhds hb).mono fun _ h => (ray_first_derivative u v h).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ E
  have d := ((hasDerivAt_id' B).div_const 2).sub ((hasDerivAt_const B ((v-u)^2)).div
    (((hasDerivAt_id' B).pow 3).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hb)))
  apply d.congr_deriv
  simp only [Pi.pow_apply];field_simp [hb];ring

theorem ray_peak_derivatives {u v B : ℝ} (hb : B≠0) (peak : B^2=|v-u|) :
    deriv (modulus u v) B=0 ∧ deriv (deriv (modulus u v)) B=2 := by
  have q : (v-u)^2=B^4 := by rw [←sq_abs (v-u),←peak];ring
  rw [(ray_first_derivative u v hb).deriv,(ray_second_derivative u v hb).deriv]
  unfold modulusSlope;rw [q];constructor <;> field_simp [hb] <;> ring

private theorem length_positive {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) : 0<Seam.cellDrift m := by
  have hk : √m∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩
  have H := (full _ hk.1 hk.2).E_lt_K
  rw [full_E,full_K] at H
  exact mul_pos (by norm_num) (sub_pos.mpr H)

theorem ray_height_maximum {u v B : ℝ} (hb : B≠0) (ha : max u v∈Ioo (0:ℝ) 1)
    (hm : modulus u v B∈Ioo (0:ℝ) 1) :
    height u v B≤1/Seam.cellDrift (max u v) ∧
    (height u v B=1/Seam.cellDrift (max u v) ↔ B^2=|v-u|) := by
  obtain ⟨h,E⟩ := ray_floor (u:=u) (v:=v) hb
  rcases h.eq_or_lt with eq|lt
  · simp [height,eq,E.mp eq.symm]
  · have L := Trial.Count.drift_increasing ha hm lt
    have H := one_div_lt_one_div_of_lt (length_positive ha) L
    exact ⟨H.le,iff_of_false H.ne (fun p => lt.ne (E.mpr p).symm)⟩

private def outerSlope (m : ℝ) := -(2*Floquet.E (√m)/(1-m))/(Seam.cellDrift m)^2

private theorem outer_derivative {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => 1/Seam.cellDrift x) (outerSlope m) m :=
  ((hasDerivAt_const m (1:ℝ)).div (Seam.drift_derivative hm) (length_positive hm).ne').congr_deriv (by unfold outerSlope;ring)

theorem ray_profile_curvature {u v B : ℝ} (hb : B≠0) (peak : B^2=|v-u|)
    (ha : max u v∈Ioo (0:ℝ) 1) :
    deriv (height u v) B=0 ∧ deriv (deriv (height u v)) B=
      -2*deriv Seam.cellDrift (max u v)/(Seam.cellDrift (max u v))^2 := by
  let m := modulus u v B
  have E : m=max u v := (ray_floor hb).2.mpr peak
  have hm : m∈Ioo (0:ℝ) 1 := E ▸ ha
  have hk : √m∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩
  have D := ray_first_derivative u v hb
  obtain ⟨zero,two⟩ := ray_peak_derivatives hb peak
  have Z : modulusSlope u v B=0 := D.deriv.symm.trans zero
  have near : ∀ᶠ x in 𝓝 B, modulus u v x∈Ioo (0:ℝ) 1 := D.continuousAt.eventually (Ioo_mem_nhds hm.1 hm.2)
  have f : deriv (height u v) =ᶠ[𝓝 B] fun x => outerSlope (modulus u v x)*deriv (modulus u v) x := by
    filter_upwards [near,eventually_ne_nhds hb] with x hx nx
    have d := ray_first_derivative u v nx
    exact ((outer_derivative hx).comp x d).deriv.trans (by rw [d.deriv])
  have out : DifferentiableAt ℝ outerSlope m := by
    have A := (hasDerivAt_completeSecond _ hk.1 hk.2).comp m (hasDerivAt_sqrt hm.1.ne')
    exact ((((A.const_mul 2).div ((hasDerivAt_const m (1:ℝ)).sub (hasDerivAt_id' m))
      (sub_pos.mpr hm.2).ne').neg).div ((Seam.drift_derivative hm).pow 2)
      (pow_ne_zero 2 (length_positive hm).ne')).differentiableAt
  have ds := (ray_second_derivative u v hb).differentiableAt.hasDerivAt
  have der : HasDerivAt outerSlope (deriv outerSlope m) (modulus u v B) := out.hasDerivAt
  have dp := (der.comp B D).mul ds
  have dd := f.deriv_eq.trans dp.deriv
  refine ⟨f.eq_of_nhds.trans (by rw [zero,mul_zero]),?_⟩
  rw [dd,zero,two,mul_zero,zero_add]
  change outerSlope m*2=_
  rw [←E,(Seam.drift_derivative hm).deriv];unfold outerSlope;ring

/-- The signed boundary coordinate. Here h is R minus the signed sine difference. -/
def endpoint (R h u : ℝ) := R*u/√(h^2+u^2)

theorem ray_boundary_equation {R h u : ℝ} (hR : 0<R) (hh : 0<h) :
    |endpoint R h u|<R ∧ endpoint R h u*h=u*√(R^2-endpoint R h u^2) := by
  let q := √(h^2+u^2)
  have pos : 0<q := sqrt_pos.mpr (by positivity)
  have qq : q^2=h^2+u^2 := sq_sqrt (by positivity)
  have ss : √(R^2-endpoint R h u^2)=R*h/q := by
    apply (sqrt_eq_iff_mul_self_eq_of_pos (by positivity : 0<R*h/q)).mpr
    change R*h/q*(R*h/q)=R^2-(R*u/q)^2
    field_simp [pos.ne']; nlinarith only [qq,congrArg (fun z : ℝ => R^2*z) qq]
  constructor
  · have U : |u|<q := by nlinarith [sq_abs u,abs_nonneg u,sq_pos_of_pos hh]
    change |R*u/q|<R
    rw [abs_div,abs_mul,abs_of_pos hR,abs_of_pos pos,div_lt_iff₀ pos]
    exact mul_lt_mul_of_pos_left U hR
  · rw [ss];change R*u/q*h=u*(R*h/q);ring

theorem ray_boundary_unique {R h u x : ℝ} (hR : 0<R) (hh : 0<h) (inside : |x|<R) :
    x*h=u*√(R^2-x^2) ↔ x=endpoint R h u := by
  obtain ⟨_,root⟩ := ray_boundary_equation (u:=u) hR hh
  refine ⟨fun H => ?_,fun eq => eq ▸ root⟩
  let q := √(h^2+u^2)
  have pos : 0<q := sqrt_pos.mpr (by positivity)
  have qq : q^2=h^2+u^2 := sq_sqrt (by positivity)
  have rad : 0<R^2-x^2 := by nlinarith [sq_abs x,abs_nonneg x, mul_pos (sub_pos.mpr inside) (add_pos_of_pos_of_nonneg hR (abs_nonneg x))]
  have e : (x*q)^2=(R*u)^2 := by
    linear_combination x^2*qq + (x*h+u*√(R^2-x^2))*H + u^2*sq_sqrt rad.le
  change x=R*u/q
  apply (eq_div_iff pos.ne').mpr
  rcases le_or_gt 0 u with hu|hu
  · have xx : 0≤x := nonneg_of_mul_nonneg_left (H ▸ mul_nonneg hu (sqrt_nonneg _)) hh
    exact (sq_eq_sq₀ (mul_nonneg xx pos.le) (mul_nonneg hR.le hu)).mp e
  · have xx : x≤0 := nonpos_of_mul_nonpos_left (H ▸ mul_nonpos_of_nonpos_of_nonneg hu.le (sqrt_nonneg _)) hh
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp e) with H|H
    · exact H
    · linarith [mul_nonpos_of_nonpos_of_nonneg xx pos.le,mul_nonpos_of_nonneg_of_nonpos hR.le hu.le]

def movingAngle (a R x : ℝ) := a-arcsin (x/R)
def movingModulus (a b R x : ℝ) :=
  modulus (sin (movingAngle a R x)^2) (sin (movingAngle b R x)^2) x

theorem ray_unit_factor {a b x : ℝ} (nx : x≠0) :
    4*x^2*(modulus (sin a^2) (sin b^2) x-1)=
      (x^2-(cos a-cos b)^2)*(x^2-(cos a+cos b)^2) := by
  unfold modulus
  rw [show sin a^2=1-cos a^2 by linarith [sin_sq_add_cos_sq a],
      show sin b^2=1-cos b^2 by linarith [sin_sq_add_cos_sq b]]
  field_simp [nx];ring

theorem ray_limiting_intervals {a b x : ℝ} (ha : 0<cos a) (hb : 0<cos b) (nx : x≠0) :
    modulus (sin a^2) (sin b^2) x<1 ↔ abs (cos a-cos b) < abs x ∧ abs x < cos a+cos b := by
  have E := ray_unit_factor (a:=a) (b:=b) nx
  have W : 0<4*x^2 := mul_pos (by norm_num) (sq_pos_of_ne_zero nx)
  have order : (cos a-cos b)^2<(cos a+cos b)^2 := by nlinarith [mul_pos ha hb]
  have F : modulus (sin a^2) (sin b^2) x<1 ↔
      (x^2-(cos a-cos b)^2)*(x^2-(cos a+cos b)^2)<0 := by
    rw [←E,mul_neg_iff]; constructor
    · intro h; exact Or.inl ⟨W,sub_neg.mpr h⟩
    · rintro (h|h) <;> linarith
  rw [F,mul_neg_iff]
  have L : abs (cos a-cos b) < abs x ↔ (cos a-cos b)^2<x^2 := by
    rw [←sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
  have U : abs x < cos a+cos b ↔ x^2<(cos a+cos b)^2 := by
    rw [←sq_lt_sq₀ (abs_nonneg _) (add_pos ha hb).le,sq_abs]
  rw [L,U];constructor
  · rintro (h|h) <;> constructor <;> linarith
  · rintro ⟨l,u⟩;exact Or.inl ⟨sub_pos.mpr l,sub_neg.mpr u⟩

private theorem rotating_cos {a x R : ℝ} (hR : 0<R) (hx : |x|<R) :
    R*cos (movingAngle a R x)=cos a*√(R^2-x^2)+sin a*x := by
  have mem := abs_lt.mp hx
  have rad : 0≤R^2-x^2 := by nlinarith [mul_nonneg (by linarith : 0≤R+x) (by linarith : 0≤R-x)]
  have C : √(1-(x/R)^2)=√(R^2-x^2)/R := by
    rw [show 1-(x/R)^2=(R^2-x^2)/R^2 by field_simp,sqrt_div rad,sqrt_sq hR.le]
  unfold movingAngle;rw [cos_sub,cos_arcsin,sin_arcsin ((le_div_iff₀ hR).mpr (by linarith)) ((div_le_iff₀ hR).mpr (by linarith)),C]
  field_simp

theorem ray_signed_endpoint {a b R x σ τ : ℝ} (hR : 0<R) (hx : |x|<R)
    (direction : 0<R-(σ*sin a-τ*sin b)) :
    x=σ*cos (movingAngle a R x)-τ*cos (movingAngle b R x) ↔
    x=endpoint R (R-(σ*sin a-τ*sin b)) (σ*cos a-τ*cos b) := by
  rw [←ray_boundary_unique hR direction hx]
  have A := rotating_cos (a:=a) hR hx
  have B := rotating_cos (a:=b) hR hx
  constructor
  · intro eq
    linear_combination R*eq+σ*A-τ*B
  · intro eq
    apply mul_left_cancel₀ hR.ne'
    linear_combination eq-σ*A+τ*B

theorem ray_moving_unit_roots {a b R x : ℝ} (hR : 2<R) (hx : |x|<R) (nx : x≠0) :
    movingModulus a b R x=1 ↔ ∃ σ∈({-1,1}:Set ℝ), ∃ τ∈({-1,1}:Set ℝ),
      x=endpoint R (R-(σ*sin a-τ*sin b)) (σ*cos a-τ*cos b) := by
  let c := cos (movingAngle a R x)
  let d := cos (movingAngle b R x)
  have F : movingModulus a b R x=1 ↔
      (x-(c-d))*(x+(c-d))*(x-(c+d))*(x+(c+d))=0 := by
    have H := ray_unit_factor (a:=movingAngle a R x) (b:=movingAngle b R x) nx
    have X : 4*x^2≠0 := by positivity
    change 4*x^2*(movingModulus a b R x-1)=_ at H
    rw [show (x-(c-d))*(x+(c-d))*(x-(c+d))*(x+(c+d))=
      (x^2-(c-d)^2)*(x^2-(c+d)^2) by ring,←H]
    simp [X,sub_eq_zero]
  have S (σ τ : ℝ) (hs : σ∈({-1,1}:Set ℝ)) (ht : τ∈({-1,1}:Set ℝ)) :
      x=σ*c-τ*d ↔ x=endpoint R (R-(σ*sin a-τ*sin b)) (σ*cos a-τ*cos b) := by
    apply ray_signed_endpoint (by linarith) hx
    simp only [mem_insert_iff,mem_singleton_iff] at hs ht
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> linarith [sin_le_one a,neg_one_le_sin a,sin_le_one b,neg_one_le_sin b]
  rw [F]
  simp only [mul_eq_zero,sub_eq_zero]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨1,by simp,1,by simp,(S 1 1 (by simp) (by simp)).mp (by linarith)⟩
    · exact ⟨-1,by simp,-1,by simp,(S (-1) (-1) (by simp) (by simp)).mp (by linarith)⟩
    · exact ⟨1,by simp,-1,by simp,(S 1 (-1) (by simp) (by simp)).mp (by linarith)⟩
    · exact ⟨-1,by simp,1,by simp,(S (-1) 1 (by simp) (by simp)).mp (by linarith)⟩
  · rintro ⟨σ,hs,τ,ht,h⟩
    have e := (S σ τ hs ht).mpr h
    simp only [mem_insert_iff,mem_singleton_iff] at hs ht
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
    · exact Or.inl (Or.inl (Or.inr (by linarith)))
    · exact Or.inr (by linarith)
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inl (Or.inl (Or.inl (by linarith)))

def cut (a b R σ τ : ℝ) := endpoint R (R-(σ*sin a-τ*sin b)) (σ*cos a-τ*cos b)

private def radialSlope (R x : ℝ) := x/√(R^2-x^2)

private theorem radial_mono {R : ℝ} (hR : 0<R) : StrictMonoOn (radialSlope R) (Ioo (-R) R) := by
  have der {x : ℝ} (hx : x∈Ioo (-R) R) :
      HasDerivAt (radialSlope R) (R^2/√(R^2-x^2)^3) x := by
    have H : 0<R^2-x^2 := by nlinarith [mul_pos (by linarith [hx.1] : 0<R+x) (sub_pos.mpr hx.2)]
    have d := (hasDerivAt_sqrt H.ne').comp x ((hasDerivAt_const x (R^2)).sub ((hasDerivAt_id' x).pow 2))
    apply ((hasDerivAt_id' x).div d (sqrt_pos.mpr H).ne').congr_deriv
    simp only [Function.comp_apply,Pi.sub_apply,Pi.pow_apply]
    field_simp [(sqrt_pos.mpr H).ne'];linear_combination 2*sq_sqrt H.le
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun x hx => (der hx).continuousAt.continuousWithinAt
  · intro x hx'
    have hx := interior_subset hx'
    rw [(der hx).deriv]
    have H : 0<R^2-x^2 := by nlinarith [mul_pos (by linarith [hx.1] : 0<R+x) (sub_pos.mpr hx.2)]
    positivity

theorem ray_endpoint_sides {a b R x σ τ : ℝ} (hR : 0<R) (hx : |x|<R)
    (direction : 0<R-(σ*sin a-τ*sin b)) :
    (σ*cos (movingAngle a R x)-τ*cos (movingAngle b R x)<x ↔ cut a b R σ τ<x) ∧
    (x<σ*cos (movingAngle a R x)-τ*cos (movingAngle b R x) ↔ x<cut a b R σ τ) := by
  let h := R-(σ*sin a-τ*sin b)
  let u := σ*cos a-τ*cos b
  let y := cut a b R σ τ
  obtain ⟨iy,ey⟩ := ray_boundary_equation (u:=u) hR direction
  change |y|<R at iy
  have rad {z : ℝ} (hz : |z|<R) : 0<√(R^2-z^2) := by
    obtain ⟨l,r⟩ := abs_lt.mp hz
    exact sqrt_pos.mpr (by nlinarith [mul_pos (by linarith : 0<R+z) (sub_pos.mpr r)])
  have fy : radialSlope R y=u/h := by
    unfold radialSlope
    exact (div_eq_div_iff (rad iy).ne' direction.ne').mpr ey
  have A := rotating_cos (a:=a) hR hx
  have B := rotating_cos (a:=b) hR hx
  have scale : R*(x-(σ*cos (movingAngle a R x)-τ*cos (movingAngle b R x)))=
      h*x-u*√(R^2-x^2) := by dsimp [h,u];linear_combination -σ*A+τ*B
  have M := radial_mono hR
  change (_ ↔ y<x) ∧ (_ ↔ x<y)
  rw [←M.lt_iff_lt (abs_lt.mp iy) (abs_lt.mp hx),←M.lt_iff_lt (abs_lt.mp hx) (abs_lt.mp iy),fy]
  unfold radialSlope
  rw [div_lt_div_iff₀ direction (rad hx),div_lt_div_iff₀ (rad hx) direction]
  constructor <;> constructor <;> intro H <;> nlinarith only [scale,mul_pos hR (sub_pos.mpr H),H,hR]

private theorem direction_pos {a b R σ τ : ℝ} (hR : 2<R)
    (hs : σ∈({-1,1}:Set ℝ)) (ht : τ∈({-1,1}:Set ℝ)) : 0<R-(σ*sin a-τ*sin b) := by
  simp only [mem_insert_iff,mem_singleton_iff] at hs ht
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> linarith [sin_le_one a,neg_one_le_sin a,sin_le_one b,neg_one_le_sin b]

/-- On the principal chart the two signed intervals are explicit, even at finite radius. -/
theorem ray_two_interval_test {a b R x : ℝ} (hR : 2<R) (hx : |x|<R) (nx : x≠0)
    (ha : 0<cos (movingAngle a R x)) (hb : 0<cos (movingAngle b R x)) :
    movingModulus a b R x<1 ↔
      x∈Ioo (cut a b R (-1) 1) (min (cut a b R 1 1) (cut a b R (-1) (-1))) ∨
      x∈Ioo (max (cut a b R 1 1) (cut a b R (-1) (-1))) (cut a b R 1 (-1)) := by
  have sides (σ τ : ℝ) (s : σ∈({-1,1}:Set ℝ)) (t : τ∈({-1,1}:Set ℝ)) :=
    ray_endpoint_sides (a:=a) (b:=b) (by linarith : 0<R) hx (direction_pos hR s t)
  have A := sides 1 1 (by simp) (by simp)
  have B := sides (-1) (-1) (by simp) (by simp)
  have C := sides 1 (-1) (by simp) (by simp)
  have D := sides (-1) 1 (by simp) (by simp)
  change modulus _ _ _<1 ↔ _
  rw [ray_limiting_intervals ha hb nx]
  simp only [mem_Ioo,lt_min_iff,max_lt_iff,←A.1,←A.2,←B.1,←B.2,←C.2,←D.1,one_mul,neg_one_mul]
  rcases le_or_gt 0 x with pos|neg
  · rw [abs_of_nonneg pos,abs_lt]
    constructor
    · rintro ⟨⟨l,r⟩,s⟩;right;exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
    · rintro (h|h) <;> constructor <;> first | constructor <;> linarith | linarith
  · rw [abs_of_neg neg,abs_lt]
    constructor
    · rintro ⟨⟨l,r⟩,s⟩;left;exact ⟨by linarith,by constructor <;> linarith⟩
    · rintro (h|h) <;> constructor <;> first | constructor <;> linarith | linarith

theorem ray_endpoint_limit (u v : ℝ) :
    Tendsto (fun R : ℝ => endpoint R (R-v) u) atTop (𝓝 u) := by
  have div0 (c : ℝ) : Tendsto (fun R : ℝ => c/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have den := (((tendsto_const_nhds (x:=(1:ℝ))).sub (div0 v)).pow 2 |>.add ((div0 u).pow 2)).sqrt
  have H : Tendsto (fun R : ℝ => u/√((1-v/R)^2+(u/R)^2)) atTop (𝓝 u) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x:=u)).div den (by norm_num)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have S : (1-v/R)^2+(u/R)^2=((R-v)^2+u^2)/R^2 := by field_simp
  rw [S,sqrt_div (by positivity),sqrt_sq hR.le];unfold endpoint;rw [div_div_eq_mul_div];ring

private theorem cut_bounds {a b R σ τ : ℝ} (hR : 2<R)
    (s : σ∈({-1,1}:Set ℝ)) (t : τ∈({-1,1}:Set ℝ)) : |cut a b R σ τ|≤2 := by
  have d := direction_pos (a:=a) (b:=b) hR s t
  have inside := (ray_boundary_equation (u:=σ*cos a-τ*cos b) (by linarith : 0<R) d).1
  let x := cut a b R σ τ
  have E : x=σ*cos (movingAngle a R x)-τ*cos (movingAngle b R x) :=
    (ray_signed_endpoint (by linarith) inside d).mpr rfl
  change |x|≤2
  calc |x| = |σ*cos (movingAngle a R x)-τ*cos (movingAngle b R x)| := congrArg abs E
       _ ≤ |σ*cos (movingAngle a R x)|+|τ*cos (movingAngle b R x)| := abs_sub _ _
       _ ≤ 2 := by
         simp only [mem_insert_iff,mem_singleton_iff] at s t
         rcases s with rfl|rfl <;> rcases t with rfl|rfl <;> simp only [abs_mul,abs_neg,abs_one,one_mul] <;> linarith [abs_le.mpr ⟨neg_one_le_cos (movingAngle a R x),cos_le_one _⟩,abs_le.mpr ⟨neg_one_le_cos (movingAngle b R x),cos_le_one _⟩]

private theorem uniform_cosine {a R x : ℝ} (ca : 0<cos a) (hR : 4<R)
    (large : 4/cos a<R) (hx : |x|≤2) : 0<cos (movingAngle a R x) := by
  have size := (div_lt_iff₀ ca).mp large
  have inside : |x|<R := by linarith
  have rot := rotating_cos (a:=a) (by linarith) inside
  have rad : 0≤R^2-x^2 := by nlinarith [mul_pos (sub_pos.mpr inside) (by linarith [abs_nonneg x] : 0<R+|x|),sq_abs x]
  have low : R/2<√(R^2-x^2) := by
    nlinarith [sq_sqrt rad,sqrt_nonneg (R^2-x^2),mul_nonneg (sub_nonneg.mpr hx) (by linarith [abs_nonneg x] : 0≤2+|x|),sq_abs x,
      mul_pos (by linarith : 0<R-4) (by linarith : 0<R+4)]
  have sinB : |sin a*x|≤2 := by
    rw [abs_mul];exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨neg_one_le_sin a,sin_le_one a⟩) (abs_nonneg x)).trans (by simpa using hx)
  exact pos_of_mul_pos_right (show 0<R*cos (movingAngle a R x) by nlinarith [mul_lt_mul_of_pos_left low ca,(abs_le.mp sinB).1]) (by linarith)

def innerLo (a b R : ℝ) := min (cut a b R 1 1) (cut a b R (-1) (-1))
def innerHi (a b R : ℝ) := max (cut a b R 1 1) (cut a b R (-1) (-1))

theorem ray_cut_order {a b : ℝ} (ha : 0<cos a) (hb : 0<cos b) (generic : cos a≠cos b) :
    ∀ᶠ R in atTop, cut a b R (-1) 1 < innerLo a b R ∧ innerLo a b R<0 ∧
      0 < innerHi a b R ∧ innerHi a b R < cut a b R 1 (-1) := by
  have C (σ τ : ℝ) : Tendsto (fun R => cut a b R σ τ) atTop (𝓝 (σ*cos a-τ*cos b)) := ray_endpoint_limit ..
  have n := (C 1 1).min (C (-1) (-1))
  have p := (C 1 1).max (C (-1) (-1))
  apply (((C (-1) 1).eventually_lt n ?_).and ((n.eventually_lt tendsto_const_nhds ?_).and
    ((tendsto_const_nhds.eventually_lt p ?_).and (p.eventually_lt (C 1 (-1)) ?_))))
  all_goals simp only [one_mul,neg_one_mul,lt_min_iff,max_lt_iff,min_lt_iff,lt_max_iff]
  · constructor <;> linarith
  · rcases lt_or_gt_of_ne generic with g|g
    · left;linarith
    · right;linarith
  · rcases lt_or_gt_of_ne generic with g|g
    · right;linarith
    · left;linarith
  · constructor <;> linarith

/-- Scalar admissibility on the forward sheet in the B parametrization. -/
def domain (a b R : ℝ) := {x : ℝ | abs x<2 ∧ x≠0 ∧ 0<cos (movingAngle a R x) ∧
  0<cos (movingAngle b R x) ∧ movingModulus a b R x∈Ioo (0:ℝ) 1}

theorem ray_eventual_domain {a b : ℝ} (ha : 0<cos a) (hb : 0<cos b) (generic : cos a≠cos b) :
    ∀ᶠ R in atTop, domain a b R=
      Ioo (cut a b R (-1) 1) (innerLo a b R) ∪ Ioo (innerHi a b R) (cut a b R 1 (-1)) := by
  filter_upwards [eventually_gt_atTop (4:ℝ),eventually_gt_atTop (4/cos a),
    eventually_gt_atTop (4/cos b),ray_cut_order ha hb generic] with R hR la lb ord
  have hr : 2<R := by linarith
  ext x
  constructor
  · rintro ⟨inside,nx,ca,cb,hm⟩
    exact (ray_two_interval_test hr (inside.trans hr) nx ca cb).mp hm.2
  · intro hx
    have nl := (abs_le.mp (cut_bounds (a:=a) (b:=b) (σ:=-1) (τ:=1) hr (by simp) (by simp))).1
    have pr := (abs_le.mp (cut_bounds (a:=a) (b:=b) (σ:=1) (τ:=-1) hr (by simp) (by simp))).2
    have inside : |x|<2 ∧ x≠0 := by
      rcases hx with h|h
      · have neg := h.2.trans ord.2.1
        exact ⟨abs_lt.mpr ⟨nl.trans_lt h.1,by linarith⟩,neg.ne⟩
      · have pos := ord.2.2.1.trans h.1
        exact ⟨abs_lt.mpr ⟨by linarith,h.2.trans_le pr⟩,pos.ne'⟩
    have A := uniform_cosine ha hR la inside.1.le
    have B := uniform_cosine hb hR lb inside.1.le
    refine ⟨inside.1,inside.2,A,B,?_,(ray_two_interval_test hr (inside.1.trans hr) inside.2 A B).mpr hx⟩
    unfold movingModulus modulus
    have pos := sq_pos_of_ne_zero inside.2
    positivity

def trial (a b R x : ℝ) : Trial := ⟨R*sin a,-R*cos a,a-b,tan (movingAngle a R x)⟩
def normalizedLevel (a b R x : ℝ) :=
  let T := trial a b R x
  T.slopeLevel T.z/R

theorem ray_trial_coordinates {a b R x : ℝ} (hR : 0<R) (inside : |x|<R) (nx : x≠0)
    (pa : movingAngle a R x∈Ioo (-(π/2)) (π/2)) :
    (trial a b R x).B=x ∧ (trial a b R x).A=R*√(1-(x/R)^2) ∧
    (trial a b R x).m=movingModulus a b R x := by
  let T := trial a b R x
  let w := movingAngle a R x
  have ang : arctan T.z=w := arctan_tan pa.1 pa.2
  have ss : T.z/T.h=sin w := ang ▸ (sin_arctan T.z).symm
  have cc : 1/T.h=cos w := ang ▸ (cos_arctan T.z).symm
  have si : sin (arcsin (x/R))=x/R :=
    sin_arcsin ((le_div_iff₀ hR).mpr (by linarith [(abs_lt.mp inside).1])) ((div_le_iff₀ hR).mpr (by linarith [(abs_lt.mp inside).2]))
  have st : a-w=arcsin (x/R) := by dsimp [w,movingAngle];ring
  have B : T.B=x := calc
    T.B = R*(sin a*cos w-cos a*sin w) := by rw [←ss,←cc];unfold Trial.B Trial.C;dsimp [T,trial];ring
    _ = x := by rw [←sin_sub,st,si];field_simp
  have A : T.A=R*√(1-(x/R)^2) := calc
    T.A = R*(cos a*cos w+sin a*sin w) := by rw [←ss,←cc];unfold Trial.A;dsimp [T,trial];ring
    _ = _ := by rw [←cos_sub,st,cos_arcsin]
  have C : T.C≠0 := by
    intro eq
    exact nx (B.symm.trans (by simp [Trial.B,eq]))
  have H := (Trial.Chart.curve_at_slope T C).symm
  rw [ang] at H
  have bt : Trial.Chart.transverse T (2*w)=x := ang ▸ (Trial.Chart.transverse_at_slope T).trans B
  refine ⟨B,A,H.trans ?_⟩
  unfold Trial.Chart.curve Trial.Chart.initial
  rw [bt];simp only [Trial.Chart.sine,show 2*w/2=w by ring,sub_zero]
  have term : w-T.θ=movingAngle b R x := by dsimp [w,T,trial,movingAngle];ring
  rw [term];unfold movingModulus modulus;change _=(x^2+2*(sin w^2+sin (movingAngle b R x)^2)+_/x^2)/4
  field_simp [nx];ring

theorem ray_residual_error {a b R x : ℝ} (hR : 0<R) (inside : |x|<R) (nx : x≠0)
    (pa : movingAngle a R x∈Ioo (-(π/2)) (π/2)) (pb : 0<cos (movingAngle b R x))
    (hm : movingModulus a b R x∈Ioo (0:ℝ) 1) :
    let lead := √(1-(x/R)^2)/Seam.cellDrift (movingModulus a b R x)
    0<lead-normalizedLevel a b R x ∧ lead-normalizedLevel a b R x<1/R := by
  let T := trial a b R x
  obtain ⟨B,A,M⟩ := ray_trial_coordinates (b:=b) hR inside nx pa
  change T.B=x at B
  change T.A=_ at A
  change T.m=_ at M
  have ca := cos_pos_of_mem_Ioo pa
  have Q : 0<1-(x/R)^2 := by
    have H := (abs_div x R ▸ (by rw [abs_of_pos hR];exact (div_lt_one hR).mpr inside) : abs (x/R)<1)
    nlinarith [mul_pos (sub_pos.mpr H) (by linarith [abs_nonneg (x/R)] : 0<1+abs (x/R)),sq_abs (x/R)]
  have adm : T.Admissible := by
    refine ⟨fun eq => nx (B.symm.trans (by simp [Trial.B,eq])),?_,?_,M ▸ hm⟩
    · have angle : movingAngle b R x=movingAngle a R x-T.θ := by dsimp [movingAngle,T,trial];ring
      rw [angle,cos_sub] at pb
      change 0<cos T.θ+tan (movingAngle a R x)*sin T.θ
      rw [tan_eq_sin_div_cos]
      apply (mul_pos_iff_of_pos_right ca).mp
      field_simp [ca.ne'];linarith
    · exact (div_pos_iff_of_pos_right T.h_pos).mp (A ▸ mul_pos hR (sqrt_pos.mpr Q) : 0<T.A)
  let L := Seam.cellDrift T.m
  have lp : 0<L := length_positive adm.2.2.2
  have res := T.residual_range adm
  have E : normalizedLevel a b R x=(T.A-T.residual adm)/L/R := by
    change T.slopeLevel T.z/R=_
    simp only [Trial.slopeLevel,dif_pos adm,Trial.physicalLevel,L]
  dsimp only
  rw [E,←M,A]
  change 0<_/L-_/L/R ∧ _/L-_/L/R<1/R
  have ident : √(1-(x/R)^2)/L-(R*√(1-(x/R)^2)-T.residual adm)/L/R=T.residual adm/L/R := by
    field_simp [lp.ne',hR.ne'];ring
  rw [ident]
  exact ⟨div_pos (div_pos res.1 lp) hR,div_lt_div_of_pos_right ((div_lt_one lp).mpr res.2) hR⟩

private theorem modulus_limit {ι : Type*} {l : Filter ι} {u v x : ι → ℝ} {a b c : ℝ}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (hx : Tendsto x l (𝓝 c)) (nc : c≠0) :
    Tendsto (fun i => modulus (u i) (v i) (x i)) l (𝓝 (modulus a b c)) := by
  exact (((hx.pow 2).add ((hu.add hv).const_mul 2)).add (((hv.sub hu).pow 2).div (hx.pow 2) (pow_ne_zero 2 nc))).div_const 4

theorem ray_normalized_limit {ι : Type*} {l : Filter ι} {X R : ι → ℝ} {a b x : ℝ}
    (hR : Tendsto R l atTop) (hx : Tendsto X l (𝓝 x)) (nx : x≠0)
    (pa : a∈Ioo (-(π/2)) (π/2)) (pb : b∈Ioo (-(π/2)) (π/2))
    (hm : modulus (sin a^2) (sin b^2) x∈Ioo (0:ℝ) 1) :
    Tendsto (fun i => normalizedLevel a b (R i) (X i)) l (𝓝 (height (sin a^2) (sin b^2) x)) := by
  let m := modulus (sin a^2) (sin b^2) x
  have frac := hx.div_atTop hR
  have angle (c : ℝ) : Tendsto (fun i => movingAngle c (R i) (X i)) l (𝓝 c) := by
    simpa [movingAngle,Pi.sub_def] using (tendsto_const_nhds (x:=c)).sub (continuous_arcsin.continuousAt.tendsto.comp frac)
  have scalar : Tendsto (fun i => movingModulus a b (R i) (X i)) l (𝓝 m) :=
    modulus_limit ((continuous_sin.continuousAt.tendsto.comp (angle a)).pow 2) ((continuous_sin.continuousAt.tendsto.comp (angle b)).pow 2) hx nx
  have D := (Seam.drift_derivative hm).continuousAt.tendsto.comp scalar
  let lead (i : ι) := √(1-(X i/R i)^2)/Seam.cellDrift (movingModulus a b (R i) (X i))
  have L : Tendsto lead l (𝓝 (height (sin a^2) (sin b^2) x)) := by
    have root := ((tendsto_const_nhds (x:=(1:ℝ))).sub (frac.pow 2)).sqrt
    simpa [height,lead,m,Pi.div_def] using root.div D (length_positive hm).ne'
  have small := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop hR
  have insideR : ∀ᶠ i in l, abs (X i)<R i :=
    ((hx.abs.eventually (eventually_lt_nhds (lt_add_one (abs x)))).and (hR.eventually_gt_atTop (abs x+1))).mono fun _ h => h.1.trans h.2
  have bounds : ∀ᶠ i in l, 0<lead i-normalizedLevel a b (R i) (X i) ∧
        lead i-normalizedLevel a b (R i) (X i)<1/R i := by
    filter_upwards [hR.eventually_gt_atTop 0,insideR,
      hx.eventually_ne nx,(angle a).eventually (Ioo_mem_nhds pa.1 pa.2),
      (continuous_cos.continuousAt.tendsto.comp (angle b)).eventually (eventually_gt_nhds (cos_pos_of_mem_Ioo pb)),
      scalar.eventually (Ioo_mem_nhds hm.1 hm.2)] with i hi inside nz a' b' m'
    exact ray_residual_error hi inside nz a' b' m'
  have err := squeeze_zero' (bounds.mono (fun _ h => h.1.le)) (bounds.mono (fun _ h => h.2.le)) small
  simpa [Pi.sub_def] using L.sub err

theorem ray_compact_profile {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2)) (pb : b∈Ioo (-(π/2)) (π/2))
    {K : Set ℝ} (compact : IsCompact K)
    (regular : ∀ x∈K, x≠0 ∧ modulus (sin a^2) (sin b^2) x∈Ioo (0:ℝ) 1) :
    TendstoUniformlyOn (normalizedLevel a b) (height (sin a^2) (sin b^2)) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact compact).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  have S : Tendsto (fun p : ℝ×ℝ => p.2) (atTop ×ˢ 𝓝[K] x) (𝓝 x) := tendsto_snd.mono_right nhdsWithin_le_nhds
  obtain ⟨nz,hm⟩ := regular x hx
  have V := ray_normalized_limit (a:=a) (b:=b) tendsto_fst S nz pa pb hm
  have M := modulus_limit (tendsto_const_nhds (x:=sin a^2)) (tendsto_const_nhds (x:=sin b^2)) S nz
  have H := (outer_derivative hm).continuousAt.tendsto.comp M
  exact (H.prodMk_nhds V).mono_right (nhds_le_uniformity _)

theorem ray_peak_pair {u v : ℝ} (generic : u≠v) (ha : max u v∈Ioo (0:ℝ) 1) :
    {B : ℝ | B≠0 ∧ modulus u v B∈Ioo (0:ℝ) 1 ∧ height u v B=1/Seam.cellDrift (max u v)}=
    {-√|v-u|,√|v-u|} := by
  let r := √|v-u|
  have pos : 0<r := sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr generic.symm))
  have rr : r^2=|v-u| := sq_sqrt (abs_nonneg _)
  ext B
  change (B≠0 ∧ _ ∧ _) ↔ B∈({-r,r}:Set ℝ)
  simp only [mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨hb,hm,hit⟩
    have e := (ray_height_maximum hb ha hm).2.mp hit
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans rr.symm)).symm
  · intro h
    have nx : B≠0 := by rcases h with rfl|rfl;exact (neg_lt_zero.mpr pos).ne;exact pos.ne'
    have sq : B^2=|v-u| := by rcases h with rfl|rfl;simpa using rr;exact rr
    have hm := (ray_floor nx).2.mpr sq
    exact ⟨nx,hm ▸ ha,(ray_height_maximum nx ha (hm ▸ ha)).2.mpr sq⟩

end SE2Inverse.RayProfile
