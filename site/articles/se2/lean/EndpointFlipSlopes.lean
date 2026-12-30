import SE2Conjugate.ChartModulus
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Polynomial Filter
open scoped Topology

private def quadratic (a b c : ℝ) : ℝ[X] := Polynomial.C a*X^2+Polynomial.C b*X+Polynomial.C c

def initialFlipPolynomial (I : Trial) : ℝ[X] :=
  quadratic (I.y^2-(sin I.θ)^2) (2*(I.x*I.y-cos I.θ*sin I.θ)) (I.x^2+(sin I.θ)^2)

def terminalFlipPolynomial (I : Trial) : ℝ[X] :=
  quadratic (-((sin I.θ)^2+I.y^2)) (-2*(I.x*I.y+cos I.θ*sin I.θ)) ((sin I.θ)^2-I.x^2)

theorem flip_polynomials (I : Trial) (z : ℝ) :
    let T := { I with z := z }
    (initialFlipPolynomial I).eval z=T.C^2+(T.D^2-z^2) ∧
    (terminalFlipPolynomial I).eval z=T.D^2-z^2-T.C^2 := by
  intro T
  simp only [initialFlipPolynomial,terminalFlipPolynomial,quadratic,eval_add,eval_mul,
    eval_C,eval_pow,eval_X,Trial.C,Trial.D,T]
  constructor <;> linear_combination -z^2*sin_sq_add_cos_sq I.θ

theorem at_most_four_flip_slopes (I : Trial) (hθ : sin I.θ ≠ 0) :
    ∃ flips : Finset ℝ, flips.card ≤ 4 ∧ ∀ z : ℝ,
      let T := { I with z := z }
      T.C ≠ 0 → (T.f=0 ∨ T.g=0 ↔ z∈flips) := by
  classical
  have P : initialFlipPolynomial I ≠ 0 := by
    intro zero
    have := congrArg (fun p : ℝ[X] => p.eval 0) zero
    simp [initialFlipPolynomial,quadratic] at this
    nlinarith only [this,sq_nonneg I.x,sq_pos_of_ne_zero hθ]
  have Q : terminalFlipPolynomial I ≠ 0 := by
    intro zero
    have := congrArg (fun p : ℝ[X] => p.coeff 2) zero
    have top (a b d : ℝ) : (quadratic a b d).coeff 2 = a := by
      simp [quadratic,coeff_C_mul]
    rw [terminalFlipPolynomial,top,coeff_zero] at this
    nlinarith only [this,sq_nonneg I.y,sq_pos_of_ne_zero hθ]
  have bound (a b c : ℝ) : (quadratic a b c).roots.toFinset.card ≤ 2 := by
    apply (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    unfold quadratic
    compute_degree
  refine ⟨(initialFlipPolynomial I).roots.toFinset ∪ (terminalFlipPolynomial I).roots.toFinset, ?_, ?_⟩
  · exact (Finset.card_union_le ..).trans (Nat.add_le_add (bound ..) (bound ..))
  · intro z T C
    have n : 2*T.C*T.h ≠ 0 := by have := T.h_pos;positivity
    obtain ⟨f,g⟩ := flip_polynomials I z
    simp only [Finset.mem_union,Multiset.mem_toFinset,mem_roots P,mem_roots Q,IsRoot.def,
      f,g,Trial.f,Trial.g,div_eq_zero_iff,n,or_false,T]

/-- At every off-seam slope, a continuous identity proved nearby for nonzero
cosines extends through the isolated endpoint flips. -/
theorem extend_across_flip (I : Trial) {z₀ : ℝ} (hθ : sin I.θ ≠ 0)
    (hc : ({I with z:=z₀} : Trial).C ≠ 0) {f g : ℝ → ℝ}
    (cf : ContinuousAt f z₀) (cg : ContinuousAt g z₀)
    (identity : ∀ᶠ z in 𝓝 z₀, let T := {I with z:=z}; T.f ≠ 0 → T.g ≠ 0 → f z = g z) :
    f z₀ = g z₀ := by
  obtain ⟨flips,_,spec⟩ := at_most_four_flip_slopes I hθ
  have good : ∀ᶠ z in 𝓝[≠] z₀, z ∉ flips :=
    nhdsNE_le_cofinite z₀ flips.finite_toSet.compl_mem_cofinite
  have seam : Continuous (fun z => ({I with z:=z} : Trial).C) := by unfold Trial.C; fun_prop
  have hit := seam.continuousAt.eventually_ne hc
  apply tendsto_nhds_unique_of_eventuallyEq (l:=𝓝[≠] z₀) cf.continuousWithinAt cg.continuousWithinAt
  filter_upwards [good,hit.filter_mono nhdsWithin_le_nhds,identity.filter_mono nhdsWithin_le_nhds] with z away hn eq
  have safe := not_or.mp (mt (spec z hn).mp away)
  exact eq safe.1 safe.2

end SE2Inverse.Trial.Chart
