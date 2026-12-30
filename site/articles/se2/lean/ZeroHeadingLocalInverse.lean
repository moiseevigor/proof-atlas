import SE2Conjugate.ZeroHeadingFullChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set
open scoped ContDiff

def headingSlope (n : ℕ) (k A η : ℝ) :=
  k*(-1)^n*sin A*sin η/speed k A

def midpointFromHeading (n : ℕ) (k A η W : ℝ) :=
  η+arcsin (W/headingSlope n k A η)

/-- The physical heading is an exact sine in the midpoint displacement. -/
theorem heading_at_quarter_turn (n : ℕ) (σ k A η b : ℝ) (hz : cos η=0) :
    (fullCellChart n σ k A (η+b)).2=headingSlope n k A η*sin b := by
  simp [fullCellChart,headingSlope,cos_add,hz]
  ring

theorem heading_slope_ne_zero {k A η : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ha : sin A≠0)
    (hz : cos η=0) (n : ℕ) : headingSlope n k A η≠0 := by
  have se : sin η≠0 := by intro h; simpa [hz,h] using sin_sq_add_cos_sq η
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hk.1.ne' (pow_ne_zero _ (by norm_num))) ha) se)
    (speed_pos k hk.1 hk.2 A).ne'

/-- The two inverse identities have explicit domains and include every
source sign. The strip selects the local inverse branch. -/
theorem midpoint_heading_inverse {k A η : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ha : sin A≠0)
    (hz : cos η=0) (n : ℕ) (σ : ℝ) :
    (∀ W : ℝ, |W/headingSlope n k A η| ≤ 1 →
      (fullCellChart n σ k A (midpointFromHeading n k A η W)).2=W) ∧
    (∀ b : ℝ, b∈Icc (-(π/2)) (π/2) →
      midpointFromHeading n k A η (fullCellChart n σ k A (η+b)).2=η+b) := by
  have den := heading_slope_ne_zero hk ha hz n
  constructor
  · intro W hw
    unfold midpointFromHeading
    rw [heading_at_quarter_turn _ _ _ _ _ _ hz,sin_arcsin (abs_le.mp hw).1 (abs_le.mp hw).2,
      mul_div_cancel₀ _ den]
  · intro b hb
    unfold midpointFromHeading
    rw [heading_at_quarter_turn _ _ _ _ _ _ hz,mul_div_cancel_left₀ _ den,arcsin_sin hb.1 hb.2]

/-- At zero heading the inverse is smooth jointly in k, A and W. -/
theorem midpoint_heading_smooth {k A η : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ha : sin A≠0)
    (hz : cos η=0) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun z : (ℝ×ℝ)×ℝ => midpointFromHeading n z.1.1 z.1.2 η z.2)
      ((k,A),0) := by
  let z : (ℝ×ℝ)×ℝ := ((k,A),0)
  have D : ContDiffAt ℝ ∞ (fun w : (ℝ×ℝ)×ℝ => headingSlope n w.1.1 w.1.2 η) z := by
    unfold headingSlope speed
    fun_prop (disch := first | exact (radicand_pos k hk.1 hk.2 A).ne' | exact (speed_pos k hk.1 hk.2 A).ne')
  have ratio := (contDiffAt_snd (𝕜:=ℝ) (p:=z) (n:=∞)).div D (heading_slope_ne_zero hk ha hz n)
  apply contDiffAt_const.add
  apply (contDiffAt_arcsin _ _).comp z ratio <;> norm_num [z]

/-- In the heading coordinate, the horizontal endpoint is even in W and
its central slice is precisely the signed restricted two-dimensional map. -/
theorem reduced_heading_slice {k A η : ℝ} (hz : cos η=0) (n : ℕ) (σ : ℝ) :
    let horizontal := fun W => (fullCellChart n σ k A (midpointFromHeading n k A η W)).1
    horizontal 0=(σ*cellU n k A, -σ*(-1)^n*cellV n k A*sin η) ∧
    ∀ W, horizontal (-W)=horizontal W := by
  intro horizontal
  have sq : sin η^2=1 := by simpa [hz] using sin_sq_add_cos_sq η
  constructor
  · simp [horizontal,fullCellChart,midpointFromHeading,cellU,speed,sq,mul_comm]
  · intro W
    have same (b : ℝ) : sin (η+-b)=sin (η+b) := by simp [sin_add,hz]
    simp only [horizontal,midpointFromHeading,neg_div,arcsin_neg,fullCellChart,speed,same]

end SE2Inverse.ZeroHeading
