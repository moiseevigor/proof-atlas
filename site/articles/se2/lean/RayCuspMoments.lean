import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace JacobiConcrete
open Real Set MeasureTheory

private theorem cusp_integrand_error {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1/2) :
    0 ≤ x / √(1-x) - x - x^2/2 ∧ x / √(1-x) - x - x^2/2 ≤ 3*x^3 := by
  let s := √(1-x)
  have ss : s^2 = 1-x := sq_sqrt (by linarith)
  have sp : 0 < s := sqrt_pos.2 (by linarith)
  have sl : s ≤ 1 := by nlinarith
  have sh : 1/2 ≤ s := by nlinarith
  have tx : 1-s ≤ x := by nlinarith [mul_nonneg sp.le (sub_nonneg.mpr sl)]
  have fac : x/s-x-x^2/2 = x*(1-s)^2*(2+s)/(2*s) := by
    field_simp [sp.ne']
    linear_combination -x*s*ss
  change 0 ≤ x/s-x-x^2/2 ∧ _
  rw [fac]
  have sq := pow_le_pow_left₀ (sub_nonneg.mpr sl) tx 2
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity : 0 < 2*s)]
    calc x*(1-s)^2*(2+s) ≤ x*x^2*3 := by gcongr; linarith
         _ ≤ 3*x^3*(2*s) := by nlinarith [mul_nonneg (pow_nonneg hx 3) (show 0 ≤ 2*s-1 by linarith)]

/-- On every complete run of half-periods, the Maxwell integral has the
first two manuscript coefficients, with an explicit one-sided cubic error. -/
theorem ray_cusp_complete_moments (j : ℕ) {m : ℝ} (hm : 0 ≤ m) (hb : m ≤ 1/2) :
    let b := (j:ℝ)*π
    let Q := ∫ t in (0:ℝ)..b, (m*sin t^2)/√(1-m*sin t^2)
    Q - (b*m/2 + 3*b*m^2/16) ∈ Icc 0 (3*b*m^3) := by
  intro b Q
  let f := fun t : ℝ => m*sin t^2 + (m^2/2)*sin t^4
  let g := fun t : ℝ => (m*sin t^2)/√(1-m*sin t^2)
  have lim (t : ℝ) : m*sin t^2 ≤ m := by simpa using mul_le_mul_of_nonneg_left (sin_sq_le_one t) hm
  have cf : Continuous f := by dsimp [f]; fun_prop
  have cg : Continuous g := by
    dsimp [g]; apply Continuous.div <;> first | fun_prop | exact fun t => (sqrt_pos.2 (by linarith [lim t])).ne'
  have err (t : ℝ) : g t - f t ∈ Icc 0 (3*m^3) := by
    have H := cusp_integrand_error (mul_nonneg hm (sq_nonneg _)) ((lim t).trans hb)
    have E : g t-f t = m*sin t^2/√(1-m*sin t^2) - m*sin t^2 - (m*sin t^2)^2/2 := by dsimp [g,f]; ring
    rw [E]; exact ⟨H.1,H.2.trans (by gcongr; exact lim t)⟩
  have lo : 0 ≤ b := by dsimp [b]; positivity
  have d : IntervalIntegrable (fun t => g t-f t) volume 0 b := (cg.sub cf).intervalIntegrable _ _
  have L := intervalIntegral.integral_nonneg (μ := volume) lo (fun t _ => (err t).1)
  have U := intervalIntegral.integral_mono_on lo d (intervalIntegrable_const (b := b)) (fun t _ => (err t).2)
  have sinb : sin b = 0 := sin_nat_mul_pi j
  have val : (∫ t in (0:ℝ)..b, f t) = b*m/2 + 3*b*m^2/16 := by
    dsimp [f]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        show (4:ℕ)=2+2 by decide,integral_sin_pow 2,integral_sin_sq]
    simp [sinb]; ring
  rw [intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (cf.intervalIntegrable _ _),val] at L U
  exact ⟨L,by simpa [smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using U⟩

/-- Cutting a terminal interval of length δ from the complete moment costs
at most 2mδ³. Both estimates hold for each individual period. -/
theorem ray_cusp_truncated_moments (j : ℕ) {m δ : ℝ} (hm : 0 ≤ m) (hb : m ≤ 1/2)
    (hd : 0 ≤ δ) :
    let b := (j:ℝ)*π
    let Q := ∫ t in (0:ℝ)..b-δ, (m*sin t^2)/√(1-m*sin t^2)
    Q - (b*m/2 + 3*b*m^2/16) ∈ Icc (-(2*m*δ^3)) (3*b*m^3) := by
  intro b Q
  let g := fun t : ℝ => (m*sin t^2)/√(1-m*sin t^2)
  have lim (t : ℝ) : m*sin t^2 ≤ m := by simpa using mul_le_mul_of_nonneg_left (sin_sq_le_one t) hm
  have cg : Continuous g := by
    dsimp [g]; apply Continuous.div <;> first | fun_prop | exact fun t => (sqrt_pos.2 (by linarith [lim t])).ne'
  have ord : b-δ ≤ b := by linarith
  have low := intervalIntegral.integral_nonneg (μ := volume) (f := g) ord
    (fun t _ => by dsimp [g]; positivity)
  have hi := intervalIntegral.integral_mono_on (μ := volume) (f := g) (g := fun _ => 2*m*δ^2)
    ord (cg.intervalIntegrable _ _) intervalIntegrable_const (by
      intro t ht
      have dist : |sin t| ≤ δ := by
        have L := Real.lipschitzWith_sin.dist_le_mul t b
        rw [Real.dist_eq,Real.dist_eq,show sin b = 0 from sin_nat_mul_pi j,sub_zero] at L
        simpa [abs_of_nonpos (sub_nonpos.mpr ht.2)] using L.trans (by simp; linarith [ht.1,ht.2,abs_of_nonpos (sub_nonpos.mpr ht.2)])
      have sq : sin t^2 ≤ δ^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) dist 2
      have sp : 0 < √(1-m*sin t^2) := sqrt_pos.2 (by linarith [lim t])
      have half : 1/2 ≤ √(1-m*sin t^2) := by nlinarith [sq_sqrt (show 0 ≤ 1-m*sin t^2 by linarith [lim t]),lim t]
      apply (div_le_iff₀ sp).mpr
      calc m*sin t^2 ≤ m*δ^2 := by gcongr
           _ ≤ 2*m*δ^2*√(1-m*sin t^2) := by nlinarith [mul_nonneg (mul_nonneg hm (sq_nonneg δ)) (sub_nonneg.mpr half)])
  have tot := ray_cusp_complete_moments j hm hb
  change (∫ t in (0:ℝ)..b, g t) - _ ∈ Icc _ _ at tot
  have split := intervalIntegral.integral_add_adjacent_intervals
    (cg.intervalIntegrable (μ := volume) 0 (b-δ)) (cg.intervalIntegrable (b-δ) b)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  change (∫ t in (0:ℝ)..b-δ, g t) - _ ∈ Icc _ _
  constructor <;> nlinarith [tot.1,tot.2]
end JacobiConcrete
