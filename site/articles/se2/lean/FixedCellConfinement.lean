import SE2Conjugate.FixedCellZeroWrap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete JacobiConcrete.Seam
open scoped Topology

/-- A fixed-cell root separated from all four limiting cuts would have a
quartic product bounded below, whereas its modulus approaches one. -/
theorem ray_fixed_cell_confinement {a b ε : ℝ} (n : ℕ) (ep : 0<ε)
    (pa : a∈Ioo (-(π/2)) (π/2)) :
    ∀ᶠ R : ℝ in atTop, ∀ x : ℝ, |x|≤2 → x≠0 →
    ∀ h : (trial a b R x).Admissible, (trial a b R x).physicalLevel h=n →
    ∃ u v : ℝ, u^2=1 ∧ v^2=1 ∧ |x-(u*cos a-v*cos b)|<ε := by
  let d := ε/2
  have dp : 0<d := by dsimp [d];positivity
  let c := 1-min (1/2:ℝ) (d^4/32)
  have hc : c∈Ioo (0:ℝ) 1 := ⟨by dsimp [c];linarith [min_le_left (1/2:ℝ) (d^4/32)],
    by dsimp [c];linarith [lt_min (by norm_num : (0:ℝ)<1/2) (by positivity : 0<d^4/32)]⟩
  have margin : 16*(1-c)<d^4 := by dsimp [c];linarith [min_le_right (1/2:ℝ) (d^4/32),pow_pos dp 4]
  have near : ∀ᶠ w : ℝ in 𝓝 0, |arcsin w|<ε/4 ∧ a-arcsin w∈Ioo (-(π/2)) (π/2) := by
    apply Filter.Eventually.and
    · exact continuous_arcsin.abs.continuousAt (Iio_mem_nhds (by simpa using (by positivity : 0<ε/4)))
    · exact (continuous_const.sub continuous_arcsin).continuousAt
        (Ioo_mem_nhds (by simpa using pa.1) (by simpa using pa.2))
  obtain ⟨δ,δp,ball⟩ := Metric.mem_nhds_iff.mp near
  have shrink : Tendsto (fun R : ℝ => 2/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [shrink.eventually (Iio_mem_nhds δp),eventually_gt_atTop (max 4 (((n:ℝ)+1)*cellDrift c+1))] with R sm big
  intro x bound nx h level
  have large := (le_max_left ..).trans_lt big
  have rp : 0<R := by linarith
  have small : |x/R|<δ := by rw [abs_div,abs_of_pos rp];exact (div_le_div_of_nonneg_right bound rp.le).trans_lt sm
  obtain ⟨arc,principal⟩ := ball (show x/R∈Metric.ball 0 δ by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using small)
  let T := trial a b R x
  have est := fixed_cell_longitudinal (b:=b) (by linarith : 2<R) bound nx principal
  have cap : 4/R≤1 := (div_le_iff₀ rp).mpr (by linarith)
  change |T.A-R|≤4/R at est
  have cm : c<T.m := by
    by_contra! contra
    obtain ⟨lo,hi⟩ := T.residual_range h
    have eq := (div_eq_iff (lo.trans hi).ne').mp level
    have lim := fixed_cell_drift_strict.monotoneOn h.2.2.2 hc contra
    change T.A-T.residual h=(n:ℝ)*cellDrift T.m at eq
    linarith [mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg n),(abs_le.mp (est.trans cap)).1,
      (le_max_right 4 (((n:ℝ)+1)*cellDrift c+1)).trans_lt big]
  let P := cos (movingAngle a R x)
  let Q := cos (movingAngle b R x)
  have coef := (ray_trial_coordinates (b:=b) rp (bound.trans_lt (by linarith)) nx principal).2.2
  have fac : (x-(P-Q))*(x+(P-Q))*(x-(P+Q))*(x+(P+Q))=4*x^2*(T.m-1) := by
    rw [coef];unfold movingModulus;rw [ray_unit_factor nx];dsimp [P,Q];ring
  have cutoff : |(x-(P-Q))| * |(x+(P-Q))| * |(x-(P+Q))| * |(x+(P+Q))|<d^4 := by
    rw [←abs_mul,←abs_mul,←abs_mul,fac,abs_mul,abs_of_nonneg (by positivity : 0≤4*x^2),
      abs_of_nonpos (sub_nonpos.mpr h.2.2.2.2.le)]
    have sq := sq_le_sq' (abs_le.mp bound).1 (abs_le.mp bound).2
    nlinarith [mul_nonneg (show 0≤4-x^2 by linarith) (sub_nonneg.mpr h.2.2.2.2.le)]
  have hit : |x-(P-Q)|<d ∨ |x+(P-Q)|<d ∨ |x-(P+Q)|<d ∨ |x+(P+Q)|<d := by
    by_contra! away
    have mul := mul_le_mul_of_nonneg (mul_le_mul_of_nonneg (mul_le_mul_of_nonneg away.1 away.2.1 dp.le (abs_nonneg _))
      away.2.2.1 (by positivity) (abs_nonneg _)) away.2.2.2 (by positivity) (abs_nonneg _)
    exact (not_lt_of_ge (by simpa only [pow_succ,pow_zero,one_mul] using mul)) cutoff
  have close (t : ℝ) : |cos (movingAngle t R x)-cos t|<ε/4 := by
    apply (abs_cos_sub_cos_le ..).trans_lt
    simpa [movingAngle] using arc
  have cp := abs_lt.mp (close a)
  have cq := abs_lt.mp (close b)
  change -(ε/4)<P-cos a ∧ P-cos a<ε/4 at cp
  change -(ε/4)<Q-cos b ∧ Q-cos b<ε/4 at cq
  rcases hit with H|H|H|H
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    rw [abs_lt] at H ⊢;dsimp [d] at H;constructor <;> linarith
  · refine ⟨-1,-1,by norm_num,by norm_num,?_⟩
    rw [abs_lt] at H ⊢;dsimp [d] at H;constructor <;> linarith
  · refine ⟨1,-1,by norm_num,by norm_num,?_⟩
    rw [abs_lt] at H ⊢;dsimp [d] at H;constructor <;> linarith
  · refine ⟨-1,1,by norm_num,by norm_num,?_⟩
    rw [abs_lt] at H ⊢;dsimp [d] at H;constructor <;> linarith
end SE2Inverse.RayProfile
