import SE2Conjugate.Construction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace SE2Inverse.NineSource
open Real Set Filter JacobiConcrete
open scoped Topology

/-- On a fixed rotating period the signed sine of the endpoint phase is
(-1)^n sin α. The heading coordinate retains its real midpoint angle. -/
def midpointHeading (k : ℝ) (n : ℕ) (α η : ℝ) :=
  -((-1:ℝ)^n*k*sin α)*cos η/speed k α

def signedParameter (k : ℝ) (n : ℕ) (α η : ℝ) :=
  -((-1:ℝ)^n*k*sin α)*sin η

theorem nine_heading_rate (k : ℝ) (n : ℕ) (α η : ℝ) :
    HasStrictDerivAt (midpointHeading k n α)
      (-signedParameter k n α η/speed k α) η := by
  have H := (((hasStrictDerivAt_cos η).const_mul (-((-1:ℝ)^n*k*sin α))).div_const (speed k α))
  apply H.congr_deriv
  unfold signedParameter
  ring

/-- The diagonal factors in the triangular source reconstruction: p depends
on α and m only; η is recovered from w locally at fixed α and m. -/
theorem nine_heading_local_inverse {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (α η : ℝ) (hn : signedParameter k n α η ≠ 0) :
    let W := midpointHeading k n α
    let a := signedParameter k n α η
    ∃ inv : ℝ → ℝ, inv (W η) = η ∧
      (∀ᶠ u in 𝓝 η, inv (W u) = u) ∧ (∀ᶠ w in 𝓝 (W η), W (inv w) = w) ∧
      HasStrictDerivAt inv (-(speed k α)/a) (W η) ∧
      deriv (fun v => 2*n*K k+firstIntegral k v) α * deriv inv (W η) = -1/a := by
  intro W a
  have pos := speed_pos k hk.1 hk.2 α
  have rate := nine_heading_rate k n α η
  have nz : -a / speed k α ≠ 0 := div_ne_zero (neg_ne_zero.mpr hn) pos.ne'
  let inv := rate.localInverse W (-a/speed k α) η nz
  have left : ∀ᶠ u in 𝓝 η, inv (W u) = u := rate.eventually_left_inverse nz
  have right : ∀ᶠ w in 𝓝 (W η), W (inv w) = w := rate.eventually_right_inverse nz
  have d : HasStrictDerivAt inv (-(speed k α)/a) (W η) := by
    apply (rate.to_localInverse nz).congr_deriv
    dsimp only [a]; field_simp [hn,pos.ne']
  refine ⟨inv,left.self_of_nhds,left,right,d,?_⟩
  rw [((hasDerivAt_firstIntegral k hk.1 hk.2 α).const_add (2*n*K k)).deriv,d.hasDerivAt.deriv]
  unfold weight
  dsimp only [a]; field_simp [hn,pos.ne']

end SE2Inverse.NineSource
