import SE2Conjugate.Crossing

/-! Three article proof steps. The hypotheses expose the geometric inputs. -/
namespace SE2Article

/-- On an increasing bracket, any continuous nonexpanding phase with values
in [0,K] intersects the expanding graph exactly once. -/
theorem folded_crossing (C : CrossingData) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc C.lo C.hi))
    (hlo : 0 ≤ f C.lo) (hhi : f C.hi ≤ C.K)
    (hs : ∀ p ∈ Set.Icc C.lo C.hi, ∀ q ∈ Set.Icc C.lo C.hi,
      p < q → f q - f p ≤ q - p) :
    ∃! p, p ∈ Set.Icc C.lo C.hi ∧ C.u p = f p := by
  let g := fun p => C.u p - f p
  have hm : StrictMonoOn g (Set.Icc C.lo C.hi) := by
    intro p hp q hq h
    have hu := C.plus_mono hp hq h
    have hv := hs p hp q hq h
    dsimp [g] at *
    linarith
  have hz : (0 : ℝ) ∈ Set.Icc (g C.lo) (g C.hi) := by
    simp only [g, C.u_lo, C.u_hi, Set.mem_Icc]
    constructor <;> linarith
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc C.lo_lt_hi.le (C.u_cont.sub hf) hz
  refine ⟨p, ⟨hp, sub_eq_zero.mp he⟩, ?_⟩
  intro q hq
  exact hm.injOn hq.1 hp ((sub_eq_zero.mpr hq.2).trans he.symm)

/-- The folded phase is the norm on the circle of circumference 2K. -/
theorem circle_crossing (C : CrossingData) (ψ : ℝ) :
    ∃! p, p ∈ Set.Icc C.lo C.hi ∧ C.u p = ‖((ψ + p : ℝ) : AddCircle (2 * C.K))‖ := by
  have hK := C.K_pos
  apply folded_crossing C
  · fun_prop
  · exact norm_nonneg _
  · have h := AddCircle.norm_le_half_period (2 * C.K)
          (x := ((ψ + C.hi : ℝ) : AddCircle (2 * C.K))) (by positivity)
    rwa [abs_of_pos (by positivity : 0 < 2 * C.K), mul_div_cancel_left₀] at h <;> norm_num
  · intro p _ q _ hpq
    have h := norm_sub_norm_le (((ψ + q : ℝ) : AddCircle (2 * C.K)))
      (((ψ + p : ℝ) : AddCircle (2 * C.K)))
    rw [← AddCircle.coe_sub] at h
    apply h.trans
    have hle : ‖(((ψ + q - (ψ + p)) : ℝ) : AddCircle (2 * C.K))‖ ≤ ‖ψ + q - (ψ + p)‖ :=
      QuotientAddGroup.norm_mk_le_norm
    simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hpq)] using hle

/-- In the first-variation argument, a kernel vector has zero time component. -/
theorem kernel_time {V : Type*} [AddCommGroup V] [Module ℝ V]
    (covector : V →ₗ[ℝ] ℝ) (u v ξ : V) (a b t : ℝ)
    (hu : covector u = 0) (hv : covector v = 0) (hξ : covector ξ = 1)
    (hk : a • u + b • v + t • ξ = 0) : t = 0 := by
  simpa [hu, hv, hξ] using congrArg covector hk

/-- The radial inequality in the positive-period cell bounds. -/
theorem cell_band {R A B L : ℝ} {n : ℕ} (hn : 0 < n) (hR : 2 < R)
    (hL : 0 ≤ L) (hr : R ^ 2 = A ^ 2 + B ^ 2) (hb : |B| < 2)
    (ha : n * L ≤ A) (ha' : A < (n + 1 : ℝ) * L) :
    Real.sqrt (R ^ 2 - 4) / (n + 1 : ℝ) ≤ L ∧ L ≤ R / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hA : 0 ≤ A := (mul_nonneg hn'.le hL).trans ha
  have hAR : A ≤ R := by nlinarith [sq_nonneg B, sq_nonneg (A - R)]
  have hB := abs_lt.mp hb
  have hroot : Real.sqrt (R ^ 2 - 4) ≤ A := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hA, by nlinarith [mul_pos (by linarith : 0 < 2 - B) (by linarith : 0 < B + 2)]⟩
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith [hroot.trans ha'.le, mul_comm L ((n : ℝ) + 1)]
  · exact (le_div_iff₀ hn').mpr (by simpa [mul_comm] using ha.trans hAR)

end SE2Article
