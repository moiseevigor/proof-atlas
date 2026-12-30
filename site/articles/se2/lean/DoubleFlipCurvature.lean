import Mathlib.Tactic

noncomputable section
namespace DoubleFlip

/-- The limiting critical quadratic in the scaled drift. -/
def critical (d κ β a : ℝ) :=
  4*d^2+2*d*κ*(β-1)*a+β*(1-κ^2)*a^2

/-- Full limiting curvature, before imposing the critical equation. -/
def curvature (d κ β L a : ℝ) :=
  a/(16*d^2*L)*((8-4*β)*d^2+(8*β-4)*d*κ*a-β*(1+3*κ^2)*a^2)

/-- The quadratic relation factors the limiting curvature at every root. -/
theorem critical_factorization {d κ β L a : ℝ} (hd : 0<d) (hL : 0<L)
    (root : critical d κ β a=0) :
    let v := κ*a/(2*d)
    β*(a/(2*d))^2=(v-1)*(β*v+1) ∧
      curvature d κ β L a=a/(4*L)*(v-1)*(β-3-4*β*v) := by
  intro v
  unfold critical at root
  dsimp only [v]
  constructor
  · field_simp [hd.ne']; linear_combination root
  · unfold curvature
    field_simp [hd.ne',hL.ne']; linear_combination -16*a*root

/-- Curvature is strictly negative at every positive critical root,
including repeated roots and parameters where the quadratic loses degree. -/
theorem curvature_negative_at_positive_root {d κ β L a : ℝ} (hd : 0<d) (hL : 0<L)
    (hb : 0<β) (ha : 0<a) (root : critical d κ β a=0) :
    curvature d κ β L a<0 := by
  obtain ⟨prod,fac⟩ := critical_factorization hd hL root
  let v := κ*a/(2*d)
  have pos : 0<(v-1)*(β*v+1) := prod ▸ mul_pos hb (sq_pos_of_pos (div_pos ha (by positivity)))
  change curvature d κ β L a=a/(4*L)*(v-1)*(β-3-4*β*v) at fac
  rw [fac,mul_assoc]
  apply mul_neg_of_pos_of_neg (div_pos ha (by positivity))
  rcases mul_pos_iff.mp pos with ⟨hv,_⟩ | ⟨hv,hw⟩
  · exact mul_neg_of_pos_of_neg hv (by nlinarith [mul_pos hb hv])
  · exact mul_neg_of_neg_of_pos hv (by linarith)

/-- A common upper bound for the three lower coefficients and a uniform
negative upper bound for the cubic coefficient suffice for the escaping roots. -/
theorem uniform_negative_tail {c₀ c₁ c₂ c₃ M ε a : ℝ} (hM : 0≤M) (he : 0<ε)
    (h₀ : c₀≤M) (h₁ : c₁≤M) (h₂ : c₂≤M) (h₃ : c₃≤ -ε)
    (ha : max 1 (3*M/ε+1)≤a) : c₀+c₁*a+c₂*a^2+c₃*a^3<0 := by
  have one : 1≤a := (le_max_left _ _).trans ha
  have cut : 3*M/ε<a := by linarith [(le_max_right (1:ℝ) (3*M/ε+1)).trans ha]
  have dom := (div_lt_iff₀ he).mp cut
  have ap : 0<a := by linarith
  have low : c₀+c₁*a+c₂*a^2≤3*M*a^2 := by
    have aa : a≤a^2 := by nlinarith [mul_nonneg ap.le (sub_nonneg.mpr one)]
    nlinarith [mul_le_mul_of_nonneg_right h₁ ap.le,
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg a),mul_le_mul_of_nonneg_left aa hM,
      mul_le_mul_of_nonneg_left (one.trans aa) hM]
  nlinarith [mul_lt_mul_of_pos_right dom (sq_pos_of_pos ap),
    mul_le_mul_of_nonneg_right h₃ (pow_nonneg ap.le 3)]

end DoubleFlip
