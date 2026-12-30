import SE2Conjugate.PhysicalLevel
import Mathlib.Analysis.SpecialFunctions.Artanh

noncomputable section
namespace SE2Inverse.Boundary
open Real Set

def boundaryTrial (R α t : ℝ) : Trial := ⟨R*sin α,-R*cos α,α+π/2,t⟩
def terminalGuard (α t : ℝ) := cos α*t-sin α
def boundaryParameter (R α t : ℝ) :=
  ((terminalGuard α t)⁻¹^2-(R^2+1))/(2*R)
def boundarySlope (R α w : ℝ) :=
  (sin α+(sqrt (R^2+2*R*w+1))⁻¹)/cos α

private theorem target_data (R α t : ℝ) :
    let I := boundaryTrial R α t
    let H := terminalGuard α t
    I.C= -R*H ∧ cos I.θ+t*sin I.θ=H ∧ I.D^2-t^2=1-H^2 ∧
    cos α*(I.x*t-I.y)=R*(1+sin α*H) := by
  intro I H
  dsimp [I,H,Trial.C,Trial.D,boundaryTrial,terminalGuard]
  simp only [sin_add,cos_add,sin_pi_div_two,cos_pi_div_two,mul_zero,mul_one,zero_add,zero_sub]
  refine ⟨by ring,by ring,?_,?_⟩
  · linear_combination (1+t^2)*sin_sq_add_cos_sq α
  · linear_combination R*sin_sq_add_cos_sq α

/-- In the original scalar inverse, the modulus deficit factors exactly in
the terminal-angle guard H and the boundary parameter w. -/
theorem boundary_modulus_deficit {R α t : ℝ} (r : R≠0) (guard : terminalGuard α t ≠ 0) :
    let I := boundaryTrial R α t
    let w := boundaryParameter R α t
    I.g= -w*terminalGuard α t/I.h ∧
      (1-I.m)*I.h^2=(terminalGuard α t)^2*(1-w^2) := by
  intro I w
  let H := terminalGuard α t
  obtain ⟨C,_,D,_⟩ := target_data R α t
  change I.C= -R*H at C
  have hc : I.C≠0 := C ▸ mul_ne_zero (neg_ne_zero.mpr r) guard
  have G : I.g= -w*H/I.h := by
    change (I.D^2-t^2-I.C^2)/(2*I.C*I.h)=_
    rw [C,D]
    dsimp [w,boundaryParameter,H]
    field_simp [r,guard,I.h_pos.ne'];ring
  refine ⟨G,?_⟩
  obtain ⟨_,_,endM⟩ := I.data_spec hc
  change I.g^2+(I.D/I.h)^2=I.m at endM
  have hh : I.h^2=1+t^2 := sq_sqrt (by positivity)
  rw [←endM,G]
  field_simp [I.h_pos.ne']
  nlinarith only [hh,D]

private theorem guard_bounds {R α t : ℝ} (large : 2<R) (hp : 0<terminalGuard α t)
    (dom : boundaryParameter R α t∈Ioo (-1) 1) : terminalGuard α t<1 := by
  let H := terminalGuard α t
  have r : 0<2*R := by linarith
  have lower := (lt_div_iff₀ r).mp dom.1
  change -1*(2*R)<H⁻¹^2-(R^2+1) at lower
  have inv : 1<H⁻¹ := by
    have nonneg : 0≤H⁻¹ := (inv_pos.mpr hp).le
    nlinarith [mul_pos (sub_pos.mpr large) (show 0<R by linarith)]
  exact (one_lt_inv₀ hp).mp inv

/-- Admissibility for the positive spatial sign is exactly the open
interval condition on w, together with the principal terminal angle. -/
theorem boundary_domain {R α t : ℝ} (large : 2<R) (principal : 0<cos α) :
    (boundaryTrial R α t).Admissible ↔
      0<terminalGuard α t ∧ boundaryParameter R α t∈Ioo (-1) 1 := by
  let I := boundaryTrial R α t
  let H := terminalGuard α t
  let w := boundaryParameter R α t
  have r : 0<R := by linarith
  obtain ⟨C,angle,D,along⟩ := target_data R α t
  constructor
  · intro a
    have hp : 0<H := by change 0<terminalGuard α t;rw [←angle];exact a.2.1
    have eq := (boundary_modulus_deficit r.ne' hp.ne').2
    have p : 0<(1-I.m)*I.h^2 := mul_pos (sub_pos.mpr a.2.2.2.2) (sq_pos_of_pos I.h_pos)
    change (1-I.m)*I.h^2=H^2*(1-w^2) at eq
    rw [eq] at p
    have := pos_of_mul_pos_right p (sq_nonneg H)
    exact ⟨hp,by constructor <;> nlinarith [sq_nonneg (w+1),sq_nonneg (w-1)]⟩
  · rintro ⟨hp,dom⟩
    have bound := guard_bounds large hp dom
    have hc : I.C≠0 := C ▸ mul_ne_zero (neg_ne_zero.mpr r.ne') hp.ne'
    have hlong : 0<1+sin α*H := by
      nlinarith [mul_nonneg (show 0≤1+sin α by linarith [neg_one_le_sin α]) hp.le]
    have hA := pos_of_mul_pos_right (show 0<cos α*(I.x*t-I.y) by rw [along];exact mul_pos r hlong) principal.le
    have eq := (boundary_modulus_deficit r.ne' hp.ne').2
    change (1-I.m)*I.h^2=H^2*(1-w^2) at eq
    have wp : 0<1-w^2 := by nlinarith [mul_pos (sub_pos.mpr dom.2) (show 0<1+w by linarith [dom.1])]
    have hi := pos_of_mul_pos_left ((show 0<(1-I.m)*I.h^2 by rw [eq];exact mul_pos (sq_pos_of_pos hp) wp)) (sq_nonneg I.h)
    have de : I.D≠0 := by
      intro zero
      change I.D^2-t^2=1-H^2 at D
      rw [zero] at D
      nlinarith [mul_pos (show 0<1-H by linarith) (show 0<1+H by linarith),sq_nonneg t]
    have mm := (I.data_spec hc).2.2
    exact ⟨hc,by change 0<cos (boundaryTrial R α t).θ+t*sin (boundaryTrial R α t).θ;rw [angle];exact hp,hA,by nlinarith [sq_pos_of_ne_zero (div_ne_zero de I.h_pos.ne'),sq_nonneg I.g],by linarith⟩

private theorem root_pos {R w : ℝ} (large : 2<R) (hw : -1≤w) :
    0 < R^2+2*R*w+1 := by
  nlinarith [mul_nonneg (show 0≤R by linarith) (show 0≤w+1 by linarith),
    sq_pos_of_pos (show 0<R-1 by linarith)]

theorem boundary_parameter_inverse {R α w : ℝ} (large : 2<R) (principal : 0<cos α)
    (hw : -1≤w) :
    let t := boundarySlope R α w
    0<terminalGuard α t ∧ boundaryParameter R α t=w := by
  intro t
  let J := sqrt (R^2+2*R*w+1)
  have jp : 0<J := sqrt_pos.mpr (root_pos large hw)
  have guard : terminalGuard α t=J⁻¹ := by
    dsimp [terminalGuard,t,boundarySlope,J];field_simp [principal.ne'];ring
  refine ⟨guard ▸ inv_pos.mpr jp,?_⟩
  rw [boundaryParameter,guard,inv_inv,show J^2=_ from sq_sqrt (root_pos large hw).le]
  field_simp [show R≠0 by linarith];ring

/-- Exactly one scalar coordinate over each admissible positive-sign trial
slope, with inverse w=Rg/B. -/
theorem boundary_coordinate_bijection {R α : ℝ} (large : 2<R) (principal : 0<cos α) :
    BijOn (boundarySlope R α) (Ioo (-1) 1) {t | (boundaryTrial R α t).Admissible} := by
  have inv := fun (w : ℝ) (hw : w∈Ioo (-1) 1) => boundary_parameter_inverse (w:=w) large principal hw.1.le
  refine ⟨fun w hw => (boundary_domain large principal).mpr ⟨(inv w hw).1,(inv w hw).2.symm ▸ hw⟩,
    fun x hx y hy eq => (inv x hx).2.symm.trans ((congrArg (boundaryParameter R α) eq).trans (inv y hy).2),?_⟩
  intro t ht
  obtain ⟨hp,hw⟩ := (boundary_domain large principal).mp ht
  let H := terminalGuard α t
  let w := boundaryParameter R α t
  have rad : R^2+2*R*w+1=H⁻¹^2 := by dsimp [w,boundaryParameter,H];field_simp [show R≠0 by linarith];ring
  refine ⟨w,hw,?_⟩
  rw [boundarySlope,rad,sqrt_sq (inv_pos.mpr hp).le,inv_inv]
  apply (div_eq_iff principal.ne').mpr
  dsimp [H,terminalGuard];ring

theorem boundary_real_chart {R α : ℝ} (large : 2<R) (principal : 0<cos α) :
    BijOn (fun z => boundarySlope R α (tanh z)) univ {t | (boundaryTrial R α t).Admissible} :=
  (boundary_coordinate_bijection large principal).comp tanh_bijOn

theorem boundary_negative_excluded {R α t : ℝ} (large : 2<R) (principal : 0<cos α) :
    ¬(boundaryTrial (-R) α t).Admissible := by
  intro neg
  let I := boundaryTrial R α t
  let N := boundaryTrial (-R) α t
  have C : N.C= -I.C := by dsimp [N,I,boundaryTrial,Trial.C];ring
  have same : N.m=I.m := by
    change (N.z^2+((N.C^2+(N.D^2-N.z^2))/(2*N.C))^2)/(1+N.z^2)=_
    rw [C];change (t^2+(((-I.C)^2+(I.D^2-t^2))/(2*(-I.C)))^2)/(1+t^2)=_
    simp [Trial.m,mul_neg,div_neg,I,boundaryTrial]
  obtain ⟨_,angle,_,along⟩ := target_data R α t
  have hp : 0<terminalGuard α t := by rw [←angle];exact neg.2.1
  have eq := (boundary_modulus_deficit (R:=R) (by linarith) hp.ne').2
  have hi : I.m<1 := same ▸ neg.2.2.2.2
  have edge := mul_pos (sub_pos.mpr hi) (sq_pos_of_pos I.h_pos)
  change 0<(1-(boundaryTrial R α t).m)*(boundaryTrial R α t).h^2 at edge
  rw [eq] at edge
  have wp := pos_of_mul_pos_right edge (sq_nonneg _)
  have wdom : boundaryParameter R α t∈Ioo (-1) 1 := by constructor <;> nlinarith [sq_nonneg (boundaryParameter R α t+1),sq_nonneg (boundaryParameter R α t-1)]
  have bound := guard_bounds large hp wdom
  have pp : 0<1+sin α*terminalGuard α t := by nlinarith [mul_nonneg (show 0≤1+sin α by linarith [neg_one_le_sin α]) hp.le]
  have A := mul_pos (show 0<R by linarith) pp
  rw [←along] at A
  have B := pos_of_mul_pos_right A principal.le
  have opposite := neg.2.2.1
  change 0<(-R*sin α)*t- -(-R)*cos α at opposite
  change 0<(R*sin α)*t- -R*cos α at B
  linarith

/-- Recover w from the actual terminal cosine and transverse displacement. -/
theorem boundary_ratio_recovery {R α t : ℝ} (large : 2<R) (principal : 0<cos α)
    (ad : (boundaryTrial R α t).Admissible) :
    let I := boundaryTrial R α t
    R*I.g/I.B = boundaryParameter R α t := by
  intro I
  have g := ((boundary_domain large principal).mp ad).1
  have hr : R≠0 := by linarith
  have eq := (boundary_modulus_deficit hr g.ne').1
  have hc := (target_data R α t).1
  change I.g= -boundaryParameter R α t*terminalGuard α t/I.h at eq
  change I.C=_ at hc
  rw [eq,Trial.B,hc]
  field_simp [hr,g.ne',I.h_pos.ne']

/-- The normalized ray data are the actual scalar inverse coordinates. -/
theorem boundary_endpoint_data {R α w : ℝ} (large : 2<R) (principal : 0<cos α) (hw : w∈Ioo (-1) 1) :
    let J := sqrt (R^2+2*R*w+1)
    let D := sqrt (cos α^2+(sin α+J)^2)
    let I := boundaryTrial R α (boundarySlope R α w)
    I.B= -R*cos α/D ∧ I.A=R*(sin α+J)/D ∧
    I.z/I.h=(1+sin α*J)/D ∧ 1/I.h=cos α*J/D ∧
    I.D/I.h= -(sin α+J)/D ∧ (cos I.θ+I.z*sin I.θ)/I.h=cos α/D ∧
    I.f= -cos α*(R+w)/D ∧ I.g= -cos α*w/D ∧
    I.m=1-(cos α^2/D^2)*(1-w^2) := by
  intro J D I
  let t := boundarySlope R α w
  have r : 0<R := by linarith
  have jp : 0<J := sqrt_pos.mpr (root_pos large hw.1.le)
  have dp : 0<D := sqrt_pos.mpr (by nlinarith [sq_pos_of_pos principal,sq_nonneg (sin α+J)])
  have dsq : D^2=cos α^2+(sin α+J)^2 := sq_sqrt (by positivity)
  have tz : I.z=(sin α+J⁻¹)/cos α := rfl
  have norm : I.h=D/(cos α*J) := by
    apply (sq_eq_sq₀ I.h_pos.le (div_pos dp (mul_pos principal jp)).le).mp
    have hh : I.h^2=1+I.z^2 := sq_sqrt (by positivity)
    rw [hh,tz];simp only [div_pow,dsq]
    field_simp [principal.ne',jp.ne']
    linear_combination (norm := ring) (J^2-1)*(sin_sq_add_cos_sq α)
  have guard : terminalGuard α t=J⁻¹ := by
    dsimp [t,boundarySlope,terminalGuard,J];field_simp [principal.ne'];ring
  obtain ⟨C,angle,_,along⟩ := target_data R α t
  change I.C=_ at C
  have B : I.B= -R*cos α/D := by rw [Trial.B,C,guard,norm];field_simp
  have A : I.A=R*(sin α+J)/D := by
    change (I.x*t-I.y)/I.h=_
    rw [norm,div_div_eq_mul_div]
    change cos α*(I.x*t-I.y)=R*(1+sin α*terminalGuard α t) at along
    rw [guard] at along
    field_simp [dp.ne',jp.ne'] at along ⊢
    linear_combination along
  have param := (boundary_parameter_inverse large principal hw.1.le).2
  have G := (boundary_modulus_deficit r.ne' (guard ▸ (inv_pos.mpr jp).ne')).1
  change I.g= -boundaryParameter R α t*terminalGuard α t/I.h at G
  change boundaryParameter R α t=w at param
  rw [param,guard,norm] at G
  have g : I.g= -cos α*w/D := by rw [G];field_simp
  have data := I.data_spec (show I.C≠0 by rw [C,guard];exact mul_ne_zero (neg_ne_zero.mpr r.ne') (inv_ne_zero jp.ne'))
  have sinb : I.D/I.h= -(sin α+J)/D := by
    have expr : I.D= -I.z*sin α-cos α := by simp [Trial.D,I,boundaryTrial,sin_add,cos_add]
    rw [expr,tz,norm];field_simp [principal.ne',jp.ne',dp.ne']
    linear_combination -J*(sin_sq_add_cos_sq α)
  refine ⟨B,A,?_,?_,sinb,?_,?_,g,?_⟩
  · rw [tz,norm];field_simp [principal.ne',jp.ne',dp.ne'];ring
  · rw [norm];field_simp
  · change (cos (boundaryTrial R α t).θ+t*sin (boundaryTrial R α t).θ)/I.h=_
    rw [angle,guard,norm];field_simp
  · linarith [data.1,B,g,show -cos α*(R+w)/D= -R*cos α/D+ -cos α*w/D by ring]
  · have eq := data.2.2
    rw [g,sinb] at eq
    rw [←eq];field_simp [dp.ne'];linear_combination -dsq

/-- For an actual endpoint on the boundary ray the transverse displacement
is a nonzero multiple of the cosine of its principal terminal angle. -/
theorem boundary_seam_excluded (J : JacobiCore) {σ ψ t R α : ℝ} (r : 0<R)
    (hx : J.toJacobiFull.endpointX σ ψ t=R*sin α)
    (hy : J.toJacobiFull.endpointY σ ψ t= -R*cos α)
    (ht : J.toJacobiFull.endpointTheta ψ t=α+π/2) : J.transverse ψ t≠0 := by
  let F := J.toJacobiFull
  let a := F.rotationAngle ψ
  let b := F.rotationAngle (F.terminalPhase ψ t)
  change a-b=α+π/2 at ht
  have ang : b=a-α-π/2 := by linarith
  have cp : 0<cos b := by
    change 0<cos (F.rotationAngle (F.terminalPhase ψ t))
    rw [F.cos_rotationAngle];exact J.d_pos _
  rw [ang,cos_sub,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_add,sin_sub] at cp
  obtain ⟨X,Y⟩ := J.endpoint_components σ ψ t
  change F.endpointX σ ψ t=σ*(F.endpointW ψ t*sin a+J.transverse ψ t*cos a) at X
  change F.endpointY σ ψ t=σ*(-(F.endpointW ψ t*cos a)+J.transverse ψ t*sin a) at Y
  rw [hx] at X
  rw [hy] at Y
  intro seam
  rw [seam] at X Y
  have wrong : R*(sin a*cos α-cos a*sin α)=0 := by
    linear_combination -(cos a)*X-(sin a)*Y
  exact (mul_pos r cp).ne' wrong

/-- All canonical positive-sign rotating sources on the boundary have a
unique real chart coordinate, including those with zero terminal cosine
coordinate g. -/
theorem boundary_source_coordinate {R α k ψ T : ℝ} (large : 2<R)
    (angle : α∈Ioo (-(π/2)) (π/2)) (hk : k∈Ioo 0 1) (time : 0<T)
    (phase : ψ∈Ico 0 (4*JacobiConcrete.K k)) :
    let J := JacobiConcrete.core k hk.1 hk.2
    let F := J.toJacobiFull
    F.endpointX 1 ψ T=R*sin α → F.endpointY 1 ψ T= -R*cos α →
    F.endpointTheta ψ T=α+π/2 →
    ∃! z : ℝ, boundarySlope R α (tanh z)=tan (F.rotationAngle ψ) := by
  intro J F hx hy ht
  let t := tan (F.rotationAngle ψ)
  let I := boundaryTrial R α t
  have off := boundary_seam_excluded J (by linarith : 0<R) hx hy ht
  have nonzero : I.θ≠0 := by change α+π/2≠0;linarith [angle.1]
  have adm := (I.exhaust hk time phase nonzero hx.symm hy.symm ht.symm rfl off).1
  have bij := boundary_real_chart large (cos_pos_of_mem_Ioo angle)
  obtain ⟨z,_,eq⟩ := bij.surjOn adm
  exact ⟨z,eq,fun q h => bij.injOn trivial trivial (h.trans eq.symm)⟩

theorem boundary_negative_source {R α k ψ T : ℝ} (large : 2<R)
    (angle : α∈Ioo (-(π/2)) (π/2)) (hk : k∈Ioo 0 1) (time : 0<T)
    (phase : ψ∈Ico 0 (4*JacobiConcrete.K k)) :
    let J := JacobiConcrete.core k hk.1 hk.2
    let F := J.toJacobiFull
    ¬(F.endpointX (-1) ψ T=R*sin α ∧ F.endpointY (-1) ψ T= -R*cos α ∧ F.endpointTheta ψ T=α+π/2) := by
  intro J F
  rintro ⟨hx,hy,ht⟩
  let I := boundaryTrial (-R) α (tan (F.rotationAngle ψ))
  have off := boundary_seam_excluded J (by linarith : 0<R) hx hy ht
  have nonzero : I.θ≠0 := by change α+π/2≠0;linarith [angle.1]
  have X : I.x=F.endpointX 1 ψ T := by
    change -R*sin α=_
    have e : F.endpointX (-1) ψ T = -F.endpointX 1 ψ T := by simp [JacobiFull.endpointX]
    rw [e] at hx;linarith
  have Y : I.y=F.endpointY 1 ψ T := by
    change -(-R)*cos α=_
    have e : F.endpointY (-1) ψ T = -F.endpointY 1 ψ T := by simp [JacobiFull.endpointY]
    rw [e] at hy;linarith
  exact boundary_negative_excluded large (cos_pos_of_mem_Ioo angle)
    (I.exhaust hk time phase nonzero X Y ht.symm rfl off).1

/-- At each real chart coordinate the canonical phase residual detects
exactly one source with the specified actual period index. -/
theorem boundary_period_source {R α : ℝ} (large : 2<R)
    (angle : α∈Ioo (-(π/2)) (π/2)) (z : ℝ) (n : ℕ) :
    let I := boundaryTrial R α (boundarySlope R α (tanh z))
    I.slopeLevel I.z=n ↔ ∃! s : Source, s.hits I ∧
      (JacobiConcrete.core s.k s.modulus_mem.1 s.modulus_mem.2).periodCount s.t=n := by
  intro I
  have ad : I.Admissible := (boundary_real_chart large (cos_pos_of_mem_Ioo angle)).mapsTo (mem_univ z)
  have nonzero : I.θ≠0 := by change α+π/2≠0;linarith [angle.1]
  have bound : |I.θ|<π := by change |α+π/2|<π;exact abs_lt.mpr ⟨by linarith [angle.1,pi_pos],by linarith [angle.2]⟩
  have val : I.slopeLevel I.z=I.physicalLevel ad := by simp [Trial.slopeLevel,ad]
  rw [val,←I.intersection_iff_level ad n]
  exact I.intersection_iff_unique n nonzero bound

theorem boundary_transverse_rate {R α w : ℝ} (large : 2<R) (principal : 0<cos α) (hw : w∈Ioo (-1) 1) :
    let J := sqrt (R^2+2*R*w+1)
    let D := sqrt (cos α^2+(sin α+J)^2)
    let rate := R^2*cos α*(sin α+J)/(J*D^3)
    HasDerivAt (fun v => (boundaryTrial R α (boundarySlope R α v)).B) rate w ∧ 0<rate := by
  intro J D rate
  let j := fun v : ℝ => sqrt (R^2+2*R*v+1)
  let d := fun v : ℝ => sqrt (cos α^2+(sin α+j v)^2)
  have rad := root_pos large hw.1.le
  have jp : 0<J := sqrt_pos.mpr rad
  have dr : 0<cos α^2+(sin α+J)^2 := by nlinarith [sq_pos_of_pos principal,sq_nonneg (sin α+J)]
  have dp : 0<D := sqrt_pos.mpr dr
  have dj : HasDerivAt j (R/J) w := by
    apply ((hasDerivAt_sqrt rad.ne').comp w ((((hasDerivAt_id' w).const_mul (2*R)).const_add (R^2)).add_const 1)).congr_deriv
    change 1/(2*J)*_ = _
    field_simp [jp.ne']
  have dd : HasDerivAt d ((sin α+J)*R/(J*D)) w := by
    apply ((hasDerivAt_sqrt dr.ne').comp w (((dj.const_add (sin α)).pow 2).const_add (cos α^2))).congr_deriv
    change 1/(2*D)*(2*(sin α+J)^1*(R/J))=_
    field_simp [jp.ne',dp.ne']
  have formula : HasDerivAt (fun v => -R*cos α/d v) rate w := by
    apply ((hasDerivAt_const w (-R*cos α)).div dd dp.ne').congr_deriv
    change (0*D-(-R*cos α)*((sin α+J)*R/(J*D)))/D^2=_
    dsimp [rate];field_simp [jp.ne',dp.ne'];ring
  have Jsq : J^2=R^2+2*R*w+1 := sq_sqrt rad.le
  have high : 1<J := by nlinarith [mul_pos (show 0<R by linarith) (show 0<1+w by linarith [hw.1]),mul_pos (show 0<R by linarith) (show 0<R-2 by linarith)]
  have b : 0<sin α+J := by linarith [neg_one_le_sin α]
  refine ⟨formula.congr_of_eventuallyEq ?_,div_pos (mul_pos (mul_pos (by positivity) principal) b) (mul_pos jp (pow_pos dp 3))⟩
  filter_upwards [Ioo_mem_nhds hw.1 hw.2] with v hv
  exact (boundary_endpoint_data large principal hv).1

/-- Both finite endpoint slopes have modulus one, while w=0 lies inside
the chart and has zero terminal cosine coordinate. -/
theorem boundary_edge_moduli {R α : ℝ} (large : 2<R) (principal : 0<cos α) :
    let I := fun w => boundaryTrial R α (boundarySlope R α w)
    (I (-1)).m=1 ∧ (I 1).m=1 ∧ (I 0).Admissible ∧ (I 0).g=0 := by
  intro I
  have r : R≠0 := by linarith
  have edge (w : ℝ) (hw : -1≤w) (sq : w^2=1) : (I w).m=1 := by
    obtain ⟨guard,param⟩ := boundary_parameter_inverse large principal hw
    have eq := (boundary_modulus_deficit r guard.ne').2
    rw [param,sq,sub_self,mul_zero] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sq_pos_of_pos (I w).h_pos).ne') |>.symm
  have zero : (0:ℝ)∈Ioo (-1) 1 := by constructor <;> norm_num
  have g := (boundary_endpoint_data large principal zero).2.2.2.2.2.2.2.1
  exact ⟨edge _ le_rfl (by norm_num),edge _ (by norm_num) (by norm_num),
    (boundary_coordinate_bijection large principal).mapsTo zero,by simpa using g⟩

end SE2Inverse.Boundary
