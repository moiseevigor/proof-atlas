import SE2Conjugate.DoubleFlipCurvature

noncomputable section
namespace DoubleFlip
open Set Filter
open scoped Topology

/-- Homogenization uses positive drift a=x/y. The boundaries x=0 and y=0
represent zero and infinite drift. The last seven arguments are absolute
coefficient errors in the critical quadratic and the scaled curvature cubic. -/
def coneQuadratic (d κ β x y : ℝ) (e : Fin 7 → ℝ) :=
  (4*d^2+e 0)*y^2+(2*d*κ*(β-1)+e 1)*x*y+(β*(1-κ^2)+e 2)*x^2

def coneCubic (d κ β x y : ℝ) (e : Fin 7 → ℝ) :=
  e 3*y^3+((8-4*β)*d^2+e 4)*x*y^2+((8*β-4)*d*κ+e 5)*x^2*y+
    (-β*(1+3*κ^2)+e 6)*x^3

/-- The projective endpoints are handled by strict inequalities too:
the constant critical coefficient is positive at zero drift and the
leading curvature coefficient is negative at infinite drift. -/
theorem compactified_root_sign {d κ β x : ℝ} (hd : 0<d) (hb : 0<β)
    (hx : x∈Icc (0:ℝ) 1) (root : coneQuadratic d κ β x (1-x) 0=0) :
    coneCubic d κ β x (1-x) 0<0 := by
  rcases hx.1.eq_or_lt with h | hp
  · subst x; simp [coneQuadratic] at root; nlinarith [sq_pos_of_pos hd]
  rcases hx.2.eq_or_lt with h | hl
  · subst x
    simp [coneCubic]
    positivity
  let y := 1-x
  have hy : 0<y := sub_pos.mpr hl
  have eq : critical d κ β (x/y)=0 := by
    change coneQuadratic d κ β x y 0=0 at root
    simp [coneQuadratic] at root
    unfold critical
    field_simp [hy.ne']; linear_combination root
  have neg := curvature_negative_at_positive_root hd (by norm_num : (0:ℝ)<1) hb (div_pos hp hy) eq
  have identity : coneCubic d κ β x y 0=16*d^2*y^3*curvature d κ β 1 (x/y) := by
    simp [coneCubic,curvature]
    field_simp [hy.ne',hd.ne']; ring
  change coneCubic d κ β x y 0<0
  rw [identity]; exact mul_neg_of_pos_of_neg (by positivity) neg

/-- On any compact family (d,κ,β) with d and β positive a single
neighborhood of zero coefficient error works for every nonnegative drift,
including roots escaping to infinity when the critical quadratic loses degree. -/
theorem compact_coefficient_stability (P : Set (ℝ×ℝ×ℝ)) (compact : IsCompact P)
    (pos : ∀ p∈P, 0<p.1 ∧ 0<p.2.2) :
    ∀ᶠ e : Fin 7 → ℝ in 𝓝 0, ∀ p∈P, ∀ a : ℝ, 0≤a →
      coneQuadratic p.1 p.2.1 p.2.2 a 1 e=0 → coneCubic p.1 p.2.1 p.2.2 a 1 e<0 := by
  let K := P ×ˢ Icc (0:ℝ) 1
  let Q := fun z : (Fin 7 → ℝ) × ((ℝ×ℝ×ℝ)×ℝ) =>
    coneQuadratic z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2 (1-z.2.2) z.1
  let H := fun z : (Fin 7 → ℝ) × ((ℝ×ℝ×ℝ)×ℝ) =>
    coneCubic z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2 (1-z.2.2) z.1
  have qc : Continuous Q := by unfold Q coneQuadratic; fun_prop
  have hc : Continuous H := by unfold H coneCubic; fun_prop
  have uniform : ∀ᶠ e in 𝓝 0, ∀ w∈K, Q (e,w) ≠ 0 ∨ H (e,w)<0 := by
    apply (compact.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro w hw
    by_cases zero : Q (0,w)=0
    · have h : H (0,w)<0 := compactified_root_sign (pos w.1 hw.1).1 (pos w.1 hw.1).2 hw.2 zero
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with z hz using Or.inr hz
    · filter_upwards [qc.continuousAt.eventually_ne zero] with z hz using Or.inl hz
  filter_upwards [uniform] with e he
  intro p hp a ha root
  let b := 1+a
  have hb : 0<b := by dsimp [b]; linarith
  have hx : a/b∈Icc (0:ℝ) 1 := ⟨div_nonneg ha hb.le,(div_le_one hb).mpr (by dsimp [b]; linarith)⟩
  have y : 1-a/b=1/b := by dsimp [b] at *; field_simp; ring
  have qscale : coneQuadratic p.1 p.2.1 p.2.2 (a/b) (1/b) e =
      coneQuadratic p.1 p.2.1 p.2.2 a 1 e/b^2 := by unfold coneQuadratic; simp only [div_eq_mul_inv,←inv_pow]; ring
  have hscale : coneCubic p.1 p.2.1 p.2.2 (a/b) (1/b) e =
      coneCubic p.1 p.2.1 p.2.2 a 1 e/b^3 := by unfold coneCubic; simp only [div_eq_mul_inv,←inv_pow]; ring
  have h := he (p,a/b) ⟨hp,hx⟩
  change coneQuadratic _ _ _ _ _ _ ≠ 0 ∨ coneCubic _ _ _ _ _ _ <0 at h
  rw [y,qscale,hscale,root,zero_div] at h
  have hneg := (div_lt_iff₀ (pow_pos hb 3)).mp (h.resolve_left (by simp))
  simpa using hneg

end DoubleFlip
