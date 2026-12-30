import SE2Conjugate.DoubleFlipCompact

noncomputable section
namespace DoubleFlip
open Set Filter
open scoped Topology

/-- Errors in the curvature cubic, in increasing powers of scaled drift. -/
def cubicError (e : Fin 4 → ℝ) (a : ℝ) := e 0+e 1*a+e 2*a^2+e 3*a^3

/-- Sampling at 0,1,2,3 controls every coefficient, without resolving the
roots of either polynomial. The four inverse interpolation rows have
absolute row sums 1, 20/3, 6, 4/3. -/
theorem four_sample_bound {δ : ℝ} (hd : 0<δ) (e : Fin 4 → ℝ)
    (samples : ∀ i : Fin 4, |cubicError e i.val|<δ) :
    ∀ j, |e j|<(20/3:ℝ)*δ := by
  have H (i : Fin 4) := abs_lt.mp (samples i)
  have h₀ := H 0
  have h₁ := H 1
  have h₂ := H 2
  have h₃ := H 3
  norm_num [cubicError] at h₀ h₁ h₂ h₃
  intro j
  fin_cases j
  · change |e 0|<_
    apply abs_lt.mpr; constructor <;> linarith only [hd,h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  · change |e 1|<_
    apply abs_lt.mpr; constructor <;> linarith only [hd,h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  · change |e 2|<_
    apply abs_lt.mpr; constructor <;> linarith only [hd,h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  · change |e 3|<_
    apply abs_lt.mpr; constructor <;> linarith only [hd,h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

/-- Transfer a physical critical root through interpolation of the cubic
error and closeness of the three coefficients of the critical quadratic. -/
theorem four_sample_transfer {d κ β ε a : ℝ} (he : 0<ε)
    (C : Fin 3 → ℝ) (e : Fin 4 → ℝ)
    (ec : ‖C-![4*d^2,2*d*κ*(β-1),β*(1-κ^2)]‖<ε)
    (id : 0=C 0+C 1*a+C 2*a^2)
    (tests : ∀ j : Fin 4, |cubicError e j.val|<ε/7)
    (stable : ∀ E : Fin 7 → ℝ, ‖E‖<ε → coneQuadratic d κ β a 1 E=0 → coneCubic d κ β a 1 E<0) :
    coneCubic d κ β a 1 0+cubicError e a<0 := by
  let G : Fin 3 → ℝ := ![4*d^2,2*d*κ*(β-1),β*(1-κ^2)]
  let E : Fin 7 → ℝ := ![C 0-G 0,C 1-G 1,C 2-G 2,e 0,e 1,e 2,e 3]
  have low (j : Fin 3) : |C j-G j|<ε := (pi_norm_lt_iff he).mp ec j
  have high (j : Fin 4) : |e j|<ε := by
    have := four_sample_bound (show 0<ε/7 by positivity) e tests j
    linarith
  have tiny : ‖E‖<ε := by
    apply (pi_norm_lt_iff he).mpr
    intro i
    fin_cases i
    · exact low 0
    · exact low 1
    · exact low 2
    · exact high 0
    · exact high 1
    · exact high 2
    · exact high 3
  have quad : coneQuadratic d κ β a 1 E=0 := by
    change (4*d^2+(C 0-4*d^2))*1^2+(2*d*κ*(β-1)+
      (C 1-2*d*κ*(β-1)))*a*1+(β*(1-κ^2)+(C 2-β*(1-κ^2)))*a^2=0
    linear_combination -id
  have h := stable E tiny quad
  have add : coneCubic d κ β a 1 E=coneCubic d κ β a 1 0+cubicError e a := by
    simp [coneCubic,cubicError,E]; ring
  exact add ▸ h

end DoubleFlip
