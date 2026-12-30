import SE2Conjugate.DoubleFlipPeriodRate

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter DoubleFlip
open scoped Topology

/-- On a fixed interior ray, an inverse-square change in squared modulus
produces a bounded change even after multiplication by the radius. -/
theorem ray_reciprocal_drift_bound {ν : ℝ} (hν : ν ∈ Ioo (0:ℝ) 1) :
    ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ ρ r : ℝ, R ≤ ρ →
      0 ≤ ν^2-r → ν^2-r ≤ 1/(4*ρ^2) →
      (ρ+1)/(2*(K (sqrt r)-Floquet.E (sqrt r))) -
        ρ/(2*(K ν-Floquet.E ν)) ≤ B := by
  obtain ⟨C,hC,H⟩ := (reciprocal_drift_rate hν).isBigO_sub.exists_pos
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp H.bound
  refine ⟨2*(C+|reciprocalDrift (ν^2)|)+1, 2+1/ε, by positivity, by positivity, ?_⟩
  intro ρ r large lo hi
  have one : 1 ≤ ρ := by have := one_div_pos.mpr hε; linarith
  have hp : 0 < ρ := by linarith
  have small : 1/ρ < ε := (div_lt_iff₀ hp).mpr (by
    have := (div_lt_iff₀ hε).mp (show 1/ε < ρ by linarith)
    linarith)
  have cut : 1/(4*ρ^2) ≤ 1/ρ := by
    apply one_div_le_one_div_of_le hp
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr one)]
  have dist : dist r (ν^2) = ν^2-r := by rw [Real.dist_eq,abs_of_nonpos (by linarith)]; ring
  have bound := ball (show r∈Metric.ball (ν^2) ε by rw [Metric.mem_ball,dist]; exact (hi.trans cut).trans_lt small)
  change ‖reciprocalDrift r-reciprocalDrift (ν^2)‖ ≤ C*‖r-ν^2‖ at bound
  simp only [Real.norm_eq_abs,abs_of_nonpos (show r-ν^2≤0 by linarith),neg_sub] at bound
  have diff := (le_abs_self (reciprocalDrift r-reciprocalDrift (ν^2))).trans bound
  have q : (ρ+1)*(ν^2-r) ≤ 1 := by
    have e := (le_div_iff₀ (by positivity)).mp hi
    have p : ρ+1 ≤ 4*ρ^2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr one)]
    nlinarith only [mul_le_mul_of_nonneg_right p lo,e]
  have est := mul_le_mul_of_nonneg_left diff (by linarith : 0 ≤ ρ+1)
  have prod := mul_le_mul_of_nonneg_left q hC.le
  have eq (s a : ℝ) : a/(2*(K (sqrt s)-Floquet.E (sqrt s)))=2*a*reciprocalDrift s := by
    unfold reciprocalDrift Floquet.length
    rw [div_eq_mul_inv,mul_inv_rev,mul_inv_rev]
    ring
  rw [eq,←sqrt_sq hν.1.le] -- use the same squared-modulus convention at the ray direction
  rw [eq]
  simp only [sqrt_sq hν.1.le]
  linarith only [est,prod,le_abs_self (reciprocalDrift (ν^2))]

end SE2Inverse.ZeroHeading
