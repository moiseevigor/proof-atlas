import SE2Conjugate.MaxwellRayCount

noncomputable section
namespace JacobiConcrete
open Set Real
open scoped Classical

/-- At the transition the selected Maxwell time is exactly the long seam
time with initial Jacobi phase F(arcsin(s/k),k). -/
theorem maxwell_threshold_long (n : ℕ) {α k : ℝ} (ha : α∈Ioo 0 (π/2))
    (hk : k∈Ioo (0:ℝ) 1) (threshold : maxwellWeight n k=sin α^2) :
    maxwellRayRadius n α k=Seam.longRadius n (sin α) (k^2) := by
  let J := core k hk.1 hk.2
  let F := J.toJacobiFull
  let p := F.toJacobiPeriodic.pM n
  let s := sin α
  let u := Seam.quarterPhase s k
  let v := (2*(n:ℝ)+2)*J.K-p
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sk := (sq_lt_sq₀ sp.le hk.1.le).mp (maxwell_threshold_radius n ha hk threshold).1
  obtain ⟨quart,ks,_⟩ := Seam.quarter_spec hk sp sk.le
  change u∈Ioc 0 J.K at quart
  change k*J.s u=s at ks
  have band := (F.toJacobiPeriodic.pM_spec n).1
  change (2*(n:ℝ)+1)*J.K<p ∧ p<(2*(n:ℝ)+2)*J.K at band
  have vin : v∈Icc 0 J.K := by dsimp [v]; constructor <;> linarith [band.1,band.2]
  have sv : J.s p^2=J.s v^2 := by
    conv_lhs => rw [show p=(2*J.K-v)+2*(n:ℝ)*J.K by dsimp [v]; ring,J.s_shift_n,J.s_reflect]
    rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have w : k^2*J.s p^2=s^2 := by
    rw [maxwellWeight,maxwellAmplitude,dif_pos hk] at threshold; exact threshold
  have uq : v=u := by
    apply J.s2_strictMonoOn.injOn vin ⟨quart.1.le,quart.2⟩
    change J.s v^2=J.s u^2
    rw [← sv]; apply mul_left_cancel₀ (pow_ne_zero 2 hk.1.ne')
    rw [w,← mul_pow,ks]
  have clock : J.seamTime u n=2*k*p := by
    change k*(4*J.K-2*u)+(n:ℝ)*(4*(k*J.K))=_
    rw [← uq]; dsimp [v]; ring
  have head := (J.seam_endpoint u ⟨quart.1,by linarith [quart.2,J.K_pos]⟩ n).2.2.2.1
  have rot : F.rotationAngle u=α := by
    change arcsin (k*J.s u)=_; rw [ks]
    exact arcsin_sin (by linarith [ha.1,pi_pos]) ha.2.le
  change F.endpointTheta u (J.seamTime u n)=2*F.rotationAngle u at head
  rw [clock,rot] at head
  have ini : (u+p)-p=u := add_sub_cancel_right u p
  have phys := maxwell_physical_radius n hk 1 (u+p) α (by norm_num) ha (show F.endpointTheta ((u+p)-p) (2*k*p)=2*α by rw [ini]; exact head)
  change J.radius 1 ((u+p)-p) (2*k*p)=_ at phys
  rw [ini,← clock] at phys
  have long := (Seam.radii_via_integral hk sp sk n).1
  rw [←phys]; change J.radius 1 u (J.seamTime u n)=(n+1:ℝ)*Floquet.length (sqrt (k^2))-2*Seam.shortIntegral s (k^2)
  rw [sqrt_sq hk.1.le]; exact long

def maxwellTransition (n : ℕ) (α : ℝ) :=
  if h : ∃ k∈Ioo (0:ℝ) 1, maxwellWeight n k=sin α^2 then h.choose else 0

def maxwellTransitionRadius (n : ℕ) (α : ℝ) :=
  maxwellRayRadius n α (maxwellTransition n α)

theorem maxwell_transition_spec (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    let k := maxwellTransition n α
    k∈Ioo (0:ℝ) 1 ∧ maxwellWeight n k=sin α^2 := by
  obtain ⟨k,h,_⟩ := maxwell_ray_count_all_radii n ha
  have ex : ∃ k∈Ioo (0:ℝ) 1, maxwellWeight n k=sin α^2 := ⟨k,h.1,h.2.1⟩
  simpa only [maxwellTransition,dif_pos ex] using ex.choose_spec

private theorem long_strict {s : ℝ} (hs : 0<s) (n : ℕ) :
    StrictMonoOn (Seam.longRadius n s) (Ioo (s^2) 1) := by
  intro a ha b hb ab
  have rt {x : ℝ} (hx : x∈Ioo (s^2) 1) : sqrt x∈Ioo s 1 := by
    refine ⟨?_,by simpa using sqrt_lt_sqrt ((sq_nonneg s).trans hx.1.le) hx.2⟩
    nlinarith [sq_sqrt ((sq_nonneg s).trans hx.1.le),hx.1,sqrt_nonneg x]
  have lt := Seam.long_increasing hs n (rt ha) (rt hb) (sqrt_lt_sqrt ((sq_nonneg s).trans ha.1.le) ab)
  simpa only [Seam.longRadius,Seam.cellDrift,sq_sqrt ((sq_nonneg s).trans ha.1.le),sq_sqrt ((sq_nonneg s).trans hb.1.le)] using lt

private theorem crit_anti {s c : ℝ} (hs : 0<s) (hc : 0<c) :
    StrictAntiOn (fun m : ℝ => 2*s*c/sqrt (m-s^2)) (Ioo (s^2) 1) := by
  intro a ha b hb ab
  exact div_lt_div_of_pos_left (by positivity) (sqrt_pos.mpr (sub_pos.mpr ha.1))
    (sqrt_lt_sqrt (sub_nonneg.mpr ha.1.le) (by linarith))

/-- The transition modulus squared is the unique solution of the
manuscript's long-branch singularity equation. -/
theorem maxwell_long_equation (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    let s := sin α
    let c := cos α
    let μ := (maxwellTransition n α)^2
    μ∈Ioo (s^2) 1 ∧ Seam.longRadius n s μ=2*s*c/sqrt (μ-s^2) ∧
      ∀ m∈Ioo (s^2) 1, Seam.longRadius n s m=2*s*c/sqrt (m-s^2) → m=μ := by
  intro s c μ
  obtain ⟨hk,weight⟩ := maxwell_transition_spec n ha
  have ⟨above,eq⟩ := maxwell_threshold_radius n ha hk weight
  have dom : μ∈Ioo (s^2) 1 := ⟨above,by dsimp [μ]; nlinarith [hk.1,hk.2]⟩
  have sol := (maxwell_threshold_long n ha hk weight).symm.trans eq
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp : 0<c := cos_pos_of_mem_Ioo ⟨by linarith [ha.1,pi_pos],ha.2⟩
  refine ⟨dom,sol,?_⟩
  intro m hm he
  rcases lt_trichotomy m μ with lt | same | gt
  · have l := long_strict sp n hm dom lt
    have r := crit_anti sp cp hm dom lt
    change 2*s*c/sqrt (μ-s^2)<2*s*c/sqrt (m-s^2) at r
    linarith
  · exact same
  · have l := long_strict sp n dom hm gt
    have r := crit_anti sp cp dom hm gt
    change 2*s*c/sqrt (m-s^2)<2*s*c/sqrt (μ-s^2) at r
    linarith

theorem maxwell_transition_lower (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    ((n:ℝ)+1/2)*Floquet.length (sin α) < maxwellTransitionRadius n α := by
  obtain ⟨hk,w⟩ := maxwell_transition_spec n ha
  have H := (maxwell_long_equation n ha).1
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sl : sin α<1 := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2) |>.trans_eq sin_pi_div_two
  change _ < maxwellRayRadius n α (maxwellTransition n α)
  rw [maxwell_threshold_long n ha hk w]
  exact (Seam.long_range sp sl n).mapsTo H

theorem finite_maxwell_periods {α : ℝ} (ha : α∈Ioo 0 (π/2)) (R : ℝ) :
    {n : ℕ | maxwellTransitionRadius n α<R}.Finite := by
  let s := sin α
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp := cos_pos_of_mem_Ioo (show α∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  have sl : s<1 := by nlinarith [sin_sq_add_cos_sq α,sq_pos_of_pos cp,show s=sin α from rfl,sq_nonneg (s-1)]
  have pos : 0<Floquet.length s := by
    have e := (full s sp sl).E_lt_K
    rw [full_E,full_K] at e
    exact mul_pos (by norm_num) (sub_pos.mpr e)
  apply (Set.finite_Iic ⌊R/Floquet.length s⌋₊).subset
  intro n hn
  apply Nat.le_floor
  apply (le_div_iff₀ pos).mpr
  have lower := (maxwell_transition_lower n ha).trans hn
  change ((n:ℝ)+1/2)*Floquet.length s<R at lower
  linarith

end JacobiConcrete
