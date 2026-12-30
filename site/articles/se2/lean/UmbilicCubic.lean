import SE2Conjugate.EdgeDifferential
import Mathlib.Algebra.CubicDiscriminant

noncomputable section
namespace JacobiConcrete.Umbilic
open Real Set

/-- Coefficients of the manuscript's proposed quadratic jet. -/
def a (k : ℝ) := K k*k^2/(2*sqrt (1-k^2))
def b (k : ℝ) := K k*k^2*sqrt (1-k^2)*((K k)^2-1)/2
def c (k : ℝ) := -(K k)^2*k*sqrt (1-k^2)
def d (k : ℝ) := K k*k

theorem critical_coefficient_signs {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) :
    0<a k ∧ 0<b k ∧ 0<d k ∧ 0<sqrt (1-k^2) ∧ 1<K k := by
  have large : 1<K k := by linarith [completeSecond_ge_one hk]
  have e : 0<K k := by linarith
  have g : 0<(K k)^2-1 := by nlinarith
  have p := hk.1
  have q : 0<sqrt (1-k^2) := sqrt_pos.mpr (by nlinarith [hk.2])
  exact ⟨by unfold a; positivity,by unfold b; positivity,by unfold d; positivity,q,large⟩

/-- At x=1 the homogeneous binary cubic becomes (b/3)y³+ay. -/
def generatingCubic (k : ℝ) : Cubic ℝ := ⟨b k/3,0,a k,0⟩

theorem critical_discriminant {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) :
    (generatingCubic k).discr= -(K k)^4*k^8*((K k)^2-1)/(12*(sqrt (1-k^2))^2) ∧
    (generatingCubic k).discr<0 := by
  obtain ⟨ap,bp,_,dp,_⟩ := critical_coefficient_signs hk crit
  have H : (generatingCubic k).discr= -4*(a k)^3*b k/3 := by unfold generatingCubic Cubic.discr; ring
  rw [H]
  constructor
  · unfold a b; field_simp [dp.ne']; ring
  · nlinarith [mul_pos (pow_pos ap 3) bp]

theorem cubic_real_zero_iff {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) (x y : ℝ) :
    a k*x^2*y+b k/3*y^3=0 ↔ y=0 := by
  obtain ⟨ap,bp,_⟩ := critical_coefficient_signs hk crit
  rw [show a k*x^2*y+b k/3*y^3=y*(a k*x^2+b k/3*y^2) by ring]
  constructor
  · intro h
    by_contra ne
    exact (mul_ne_zero ne (ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg ap.le (sq_nonneg _))
      (mul_pos (by positivity) (sq_pos_of_ne_zero ne))))) h
  · rintro rfl; ring

/-- Reduction of the regular-parameter quadratic modulo the y-partial
of the generating cubic. The remaining x² coefficient is positive. -/
theorem parameter_reduction {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) :
    let γ := k/(2*sqrt (1-k^2)*((K k)^2-1))
    0<γ ∧ ∀ x y : ℝ, -(a k/d k)*x^2+c k/2*y^2 =
      γ*x^2+c k/(2*b k)*(a k*x^2+b k*y^2) := by
  intro γ
  obtain ⟨ap,bp,dp,root,large⟩ := critical_coefficient_signs hk crit
  have e : K k≠0 := by linarith
  have g : 0<(K k)^2-1 := by nlinarith
  refine ⟨div_pos hk.1 (mul_pos (mul_pos (by norm_num) root) g),?_⟩
  intro x y
  dsimp [γ,a,b,c,d]
  field_simp [e,hk.1.ne',g.ne',root.ne']
  ring

/-- The nonzero pairing obstruction forces both diagonal entries to vanish.
The off-diagonal entries differ by the scale 2a/d. -/
theorem pairing_constraints {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k)
    {m₁₁ m₁₂ m₂₁ m₂₂ : ℝ} (xy : m₁₂*d k=2*m₂₁*a k)
    (yy : m₂₂*d k=2*m₁₁*b k) (reg : m₁₁*c k= -m₂₂) :
    m₁₁=0 ∧ m₂₂=0 ∧ m₁₂=(2*a k/d k)*m₂₁ := by
  obtain ⟨_,_,dp,root,_⟩ := critical_coefficient_signs hk crit
  have obstruction : c k*d k+2*b k= -k*sqrt (1-k^2)*d k := by unfold b c d; ring
  have ne : c k*d k+2*b k≠0 := obstruction ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk.1.ne') root.ne') dp.ne'
  have eq : m₁₁*(c k*d k+2*b k)=0 := by linear_combination d k*reg-yy
  have z := (mul_eq_zero.mp eq).resolve_right ne
  exact ⟨z,by simpa [z] using reg.symm,by field_simp [dp.ne']; linarith⟩

end JacobiConcrete.Umbilic
