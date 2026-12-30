import SE2Conjugate.PureOrientation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace SE2Inverse.PureOrientation
open Real Set MeasureTheory

def controlSpeed (u ω : ℝ → ℝ) (t : ℝ) := sqrt ((u t)^2+(ω t)^2)

/-- The lifted angular displacement bounds the length cost from below for
integrable controls, including paths that translate during the flight. -/
theorem lift_length_bound {T : ℝ} (hT : 0 ≤ T) (u ω : ℝ → ℝ)
    (hw : IntervalIntegrable ω volume 0 T)
    (hs : IntervalIntegrable (controlSpeed u ω) volume 0 T) :
    |∫ t in (0:ℝ)..T, ω t| ≤ ∫ t in (0:ℝ)..T, controlSpeed u ω t := by
  apply (intervalIntegral.abs_integral_le_integral_abs hT).trans
  apply intervalIntegral.integral_mono_on hT (by simpa only [Real.norm_eq_abs] using hw.norm) hs
  intro t _
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (u t)])

/-- For the principal heading in (-π,π], classify all shortest winding lifts.
The second equality case occurs only at the identified endpoint π. -/
theorem shortest_heading_lifts {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) (n : ℤ) :
    |θ| ≤ |θ+2*π*n| ∧ (|θ+2*π*n|=|θ| ↔ n=0 ∨ θ=π ∧ n= -1) := by
  obtain ⟨hl,hr⟩ := hθ
  have P := Real.pi_pos
  by_cases z : n=0
  · simp [z]
  by_cases m : n= -1
  · subst n
    have neg : θ+2*π*((-1 : ℤ):ℝ) ≤ 0 := by push_cast; linarith
    rw [abs_of_nonpos neg]
    push_cast
    constructor
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · constructor
      · intro h
        rcases le_or_gt 0 θ with hθ|hθ
        · rw [abs_of_nonneg hθ] at h; exact Or.inr ⟨by linarith,trivial⟩
        · rw [abs_of_neg hθ] at h; linarith
      · rintro (hn|⟨rfl,_⟩)
        · norm_num at hn
        · rw [abs_of_pos P]; ring
  have strict : |θ| < |θ+2*π*n| := by
    rcases lt_or_gt_of_ne z with hn|hn
    · have h : (n:ℝ) ≤ -2 := by exact_mod_cast (show n ≤ -2 by omega)
      have bound := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*π by positivity)
      rw [abs_of_neg (show θ+2*π*n<0 by linarith)]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    · have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have bound := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*π by positivity)
      rw [abs_of_pos (show 0<θ+2*π*n by linarith)]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
  exact ⟨strict.le,by simp [strict.ne',z,m]⟩

/-- Lengths of horizontal control paths returning to their starting spatial
point with lifted displacement Θ. The lifted heading starts at zero. -/
def returnLengths (Θ : ℝ) : Set ℝ := {L | ∃ (T : ℝ) (u ω : ℝ → ℝ),
  0 ≤ T ∧ IntervalIntegrable u volume 0 T ∧ IntervalIntegrable ω volume 0 T ∧
  IntervalIntegrable (controlSpeed u ω) volume 0 T ∧
  (∫ t in (0:ℝ)..T, ω t) = Θ ∧
  (∫ t in (0:ℝ)..T, u t*cos (∫ s in (0:ℝ)..t, ω s)) = 0 ∧
  (∫ t in (0:ℝ)..T, u t*sin (∫ s in (0:ℝ)..t, ω s)) = 0 ∧
  L = ∫ t in (0:ℝ)..T, controlSpeed u ω t}

/-- A constant angular control realizes the least length in every lift. -/
theorem least_return_length (Θ : ℝ) : IsLeast (returnLengths Θ) |Θ| := by
  constructor
  · refine ⟨1,fun _ => 0,fun _ => Θ,by norm_num,intervalIntegrable_const,
      intervalIntegrable_const,intervalIntegrable_const,?_,?_,?_,?_⟩
    all_goals simp [controlSpeed, Real.sqrt_sq_eq_abs]
  · rintro L ⟨T,u,ω,hT,_,hw,hs,angle,_,_,rfl⟩
    simpa only [angle] using lift_length_bound hT u ω hw hs

/-- Among all spatial-return paths and all windings the least cost is the
principal absolute heading. The winding equality test includes the π tie. -/
theorem minimizing_return_windings {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) :
    IsLeast (⋃ n : ℤ, returnLengths (θ+2*π*n)) |θ| ∧
    ∀ n : ℤ, |θ| ∈ returnLengths (θ+2*π*n) ↔ n=0 ∨ θ=π ∧ n= -1 := by
  constructor
  · constructor
    · apply mem_iUnion.mpr
      exact ⟨0,by simpa using (least_return_length θ).1⟩
    · intro L h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact (shortest_heading_lifts hθ n).1.trans ((least_return_length _).2 hn)
  · intro n
    obtain ⟨bound,equality⟩ := shortest_heading_lifts hθ n
    constructor
    · intro h
      exact equality.mp (le_antisymm ((least_return_length _).2 h) bound)
    · intro h
      rw [← equality.mpr h]
      exact (least_return_length _).1

/-- An arclength-parametrized pure rotation minimizes precisely in the
shortest lifts. This compares its time against all horizontal competitors. -/
theorem rotation_source_minimizes_iff {θ T σ : ℝ} (hθ : θ ∈ Ioc (-π) π)
    (n : ℤ) (ht : 0 < T) (hs : σ^2=1) (endpoint : θ+2*π*n = -σ*T) :
    IsLeast (⋃ j : ℤ, returnLengths (θ+2*π*j)) T ↔ n=0 ∨ θ=π ∧ n= -1 := by
  have time := ((lift_time_sign _ _ _ ht).mp ⟨hs,endpoint⟩).2.1
  have least := (minimizing_return_windings hθ).1
  have winding := (shortest_heading_lifts hθ n).2
  rw [time]
  exact ⟨fun h => winding.mp (h.unique least),fun h => (winding.mpr h).symm ▸ least⟩

theorem identity_no_positive_minimum {T : ℝ} (ht : 0 < T) :
    ¬ IsLeast (⋃ n : ℤ, returnLengths (0+2*π*n)) T := by
  intro h
  have dom : (0:ℝ) ∈ Ioc (-π) π := ⟨neg_lt_zero.mpr pi_pos,pi_pos.le⟩
  have eq := h.unique (minimizing_return_windings dom).1
  exact ht.ne' (by simpa only [abs_zero] using eq)

end SE2Inverse.PureOrientation
