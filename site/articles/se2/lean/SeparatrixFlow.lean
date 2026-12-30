import SE2Conjugate.NonoscillatingWinding

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

def separatrixAngle (u : ℝ) := arcsin (tanh u)

theorem separatrix_rates (u : ℝ) :
    HasDerivAt tanh (1/cosh u^2) u ∧ HasDerivAt separatrixAngle (1/cosh u) u := by
  have c := (cosh_pos u).ne'
  have id := cosh_sq_sub_sinh_sq u
  have tan : HasDerivAt tanh (1/cosh u^2) u := by
    rw [show tanh=(fun x => sinh x/cosh x) from funext tanh_eq_sinh_div_cosh]
    apply ((hasDerivAt_sinh u).div (hasDerivAt_cosh u) c).congr_deriv
    field_simp [c];nlinarith
  refine ⟨tan,?_⟩
  have sq : sqrt (1-tanh u^2)=1/cosh u := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by nlinarith [neg_one_lt_tanh u,tanh_lt_one u,mul_pos (sub_pos.mpr (tanh_lt_one u)) (show 0<1+tanh u by linarith [neg_one_lt_tanh u])])]
    rw [tanh_eq_sinh_div_cosh];field_simp [c];nlinarith
  apply ((hasDerivAt_arcsin (neg_one_lt_tanh u).ne' (tanh_lt_one u).ne).comp u tan).congr_deriv
  rw [sq];field_simp [c]

def separatrixFlow (ε σ p t : ℝ) : State :=
  let θ := fun s => σ*(separatrixAngle p-separatrixAngle (p+s))
  let v := fun s => ε*tanh (p+s)
  ![∫ s in (0:ℝ)..t, v s*cos (θ s), ∫ s in (0:ℝ)..t, v s*sin (θ s),
    θ t,v t,-σ/cosh (p+t),ε*σ/cosh (p+t)]

theorem separatrix_flow_solves {ε σ : ℝ} (e : ε^2=1) (h : σ^2=1) (p t : ℝ) :
    HasDerivAt (separatrixFlow ε σ p) (hamiltonianField (separatrixFlow ε σ p t)) t := by
  let u := p+t
  have c : cosh u≠0 := (cosh_pos _).ne'
  have du := (hasDerivAt_id' t).const_add p
  have tan := (separatrix_rates u).1.comp t du
  have ang := (separatrix_rates u).2.comp t du
  have ch := (hasDerivAt_cosh u).comp t du
  have velocity : Continuous (fun s : ℝ => ε*tanh (p+s)) := by
    apply continuous_const.mul;exact (continuous_iff_continuousAt.mpr fun x => (separatrix_rates x).1.continuousAt).comp (by fun_prop)
  have theta : Continuous (fun s : ℝ => σ*(separatrixAngle p-separatrixAngle (p+s))) := by
    apply continuous_const.mul;apply continuous_const.sub
    exact (continuous_iff_continuousAt.mpr fun x => (separatrix_rates x).2.continuousAt).comp (by fun_prop)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · have C := velocity.mul (continuous_cos.comp theta)
    exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _) C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  · have C := velocity.mul (continuous_sin.comp theta)
    exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _) C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  · apply ((ang.const_sub (separatrixAngle p)).const_mul σ).congr_deriv
    change σ*(-(1/cosh u*1))= -σ/cosh u;ring
  · apply (tan.const_mul ε).congr_deriv
    change ε*(1/cosh u^2*1)= -(-σ/cosh u)*(ε*σ/cosh u)
    field_simp [c];linear_combination -ε*h
  · apply ((hasDerivAt_const t (-σ)).div ch c).congr_deriv
    change (0*cosh u-(-σ)*(sinh u*1))/cosh u^2=(ε*tanh u)*(ε*σ/cosh u)
    rw [tanh_eq_sinh_div_cosh];field_simp [c];linear_combination -σ*sinh u*e
  · apply ((hasDerivAt_const t (ε*σ)).div ch c).congr_deriv
    change (0*cosh u-(ε*σ)*(sinh u*1))/cosh u^2=(ε*tanh u)*(-σ/cosh u)
    rw [tanh_eq_sinh_div_cosh];field_simp [c];ring

theorem separatrix_angle_trig (u : ℝ) :
    sin (separatrixAngle u)=tanh u ∧ cos (separatrixAngle u)=1/cosh u := by
  refine ⟨sin_arcsin (neg_one_lt_tanh u).le (tanh_lt_one u).le,?_⟩
  have ha : separatrixAngle u∈Ioo (-(π/2)) (π/2) :=
    ⟨neg_pi_div_two_lt_arcsin.mpr (neg_one_lt_tanh u),arcsin_lt_pi_div_two.mpr (tanh_lt_one u)⟩
  apply (sq_eq_sq₀ (cos_pos_of_mem_Ioo ha).le (by positivity)).mp
  rw [cos_sq',separatrixAngle,sin_arcsin (neg_one_lt_tanh u).le (tanh_lt_one u).le,tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos u).ne']
  linarith [cosh_sq_sub_sinh_sq u]

end JacobiConcrete.Winding
