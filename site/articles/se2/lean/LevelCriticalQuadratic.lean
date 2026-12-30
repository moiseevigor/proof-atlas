import SE2Conjugate.ChartModulus

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real

/-- An admissible principal chart point at which the terminal signed cosine vanishes. -/
theorem admissible_terminal_zero :
    let I : Trial := ⟨1/2, -1, π/6, 0⟩
    I.Admissible ∧ I.m = 1/4 ∧ I.f = 1/2 ∧ I.g = 0 := by
  dsimp [Trial.Admissible, Trial.m, Trial.f, Trial.g, Trial.D, Trial.C, Trial.h]
  norm_num [Real.sin_pi_div_six, Real.cos_pi_div_six, Set.mem_Ioo]

/-- At fixed endpoint data this quadratic tests stationarity given the two rate
identities of the manuscript. Its coefficients vary along the chart. -/
theorem level_critical_quadratic
    {m B C L E A S Q Δ N dm dN : ℝ} (m1 : m < 1)
    (b : B ≠ 0) (c : C ≠ 0) (l : L ≠ 0)
    (modulus_rate : B * dm = C * (A-S))
    (level_value : N = (A-Q)/L)
    (level_rate : L*dN = -(m*B)/(2*C) - dm/(2*(1-m))*(S+Δ+4*N*E)) :
    dN = 0 ↔
      (4*E/L)*(A-S)^2+(S+Δ+(4*E/L)*(S-Q))*(A-S)+m*(1-m)*B^2/C^2 = 0 := by
  have one : 1-m ≠ 0 := by linarith
  have dm_eq : dm = C*(A-S)/B := (eq_div_iff b).mpr (by linarith only [modulus_rate])
  have scaled : (2*(1-m)*B/C)*(L*dN) =
      -((4*E/L)*(A-S)^2+(S+Δ+(4*E/L)*(S-Q))*(A-S)+m*(1-m)*B^2/C^2) := by
    rw [level_rate, dm_eq, level_value]
    field_simp [one,b,c,l]
    ring
  have nz : 2*(1-m)*B/C ≠ 0 := by positivity
  constructor
  · intro h
    rw [h,mul_zero,mul_zero] at scaled
    linarith only [scaled]
  · intro h
    rw [h,neg_zero,mul_eq_zero] at scaled
    exact (mul_eq_zero.mp (scaled.resolve_left nz)).resolve_left l

theorem endpoint_square_product (m s c d : ℝ) (h : c^2+s^2=m) (r : d^2+s^2=1) :
      s^2*d^2 = m*(1-m)+c^2*(2*m-1-c^2) := by
    rw [show d^2=1-s^2 by linarith only [r],show s^2=m-c^2 by linarith only [h]]
    ring

/-- The factor left after cancelling the endpoint cosines is a polynomial,
so it has a value even when an endpoint cosine vanishes. -/
theorem critical_numerator_factor {s₀ c₀ d₀ s₁ c₁ d₁ m : ℝ}
    (circle₀ : c₀^2+s₀^2=m) (circle₁ : c₁^2+s₁^2=m)
    (rot₀ : d₀^2+s₀^2=1) (rot₁ : d₁^2+s₁^2=1) :
    (c₁*s₀*d₀-c₀*s₁*d₁)^2 - m*(1-m)*(c₀-c₁)^2 =
      c₀*c₁*(c₀*c₁*(4*m-2-c₀^2-c₁^2)+2*(m*(1-m)-s₀*d₀*s₁*d₁)) := by
  linear_combination c₁^2 * endpoint_square_product m s₀ c₀ d₀ circle₀ rot₀ +
    c₀^2 * endpoint_square_product m s₁ c₁ d₁ circle₁ rot₁

/-- The actual chart supplies the modulus derivative used in the quadratic
test. Only the level value and the level derivative still need to be supplied. -/
theorem chart_critical_test (I : Trial) (t : ℝ) (N : ℝ → ℝ) (E L Q Δ : ℝ)
    (b : transverse I t ≠ 0) (c₀ : initial I t ≠ 0) (c₁ : terminal I t ≠ 0)
    (m1 : curve I t < 1) (l : L ≠ 0) :
    let A := I.x*sine 0 t-I.y*cosine 0 t
    let C := initial I t*terminal I t
    let S := sine 0 t*cosine 0 t/initial I t-sine I.θ t*cosine I.θ t/terminal I t
    N t = (A-Q)/L →
    L*deriv N t = -(curve I t*transverse I t)/(2*C) -
      deriv (curve I) t/(2*(1-curve I t))*(S+Δ+4*N t*E) →
    (deriv N t = 0 ↔
      (4*E/L)*(A-S)^2+(S+Δ+(4*E/L)*(S-Q))*(A-S)+
        curve I t*(1-curve I t)*(transverse I t)^2/C^2 = 0) := by
  intro A C S value rate
  apply level_critical_quadratic m1 b (mul_ne_zero c₀ c₁) l _ value rate
  rw [curve_first_identity I b]
  dsimp only [A,C,S]
  field_simp [c₀,c₁]
  <;> ring

end SE2Inverse.Trial.Chart
