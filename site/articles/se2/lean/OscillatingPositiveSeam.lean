import SE2Conjugate.OscillatingUSeamUnique

noncomputable section
namespace JacobiConcrete.Winding
open Real Set Filter Topology HalfTurn

private theorem drift_mono_amplitude {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    Monotone (fun A => seamDrift A k) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ hk.1.le
  apply sub_nonneg.mp
  change 0 ≤ arcDisplacement k a b
  rw [arc_density hk]
  exact intervalIntegral.integral_nonneg hab (fun t _ => by positivity [speed_pos k hk.1 hk.2 t])

/-- The positive branch in the manuscript. -/
def positiveSeamLevel (n : ℕ) (w k : ℝ) :=
  sqrt (1+w^2)*seamDrift (n*π+arctan (w/sqrt (1-k^2))) k+k*w/sqrt (1-k^2+w^2)

/-- The amplitude increases with k, the fixed-amplitude drift increases
strictly, and the rational correction is nondecreasing. -/
theorem oscillating_positive_increasing {w : ℝ} (hw : 0≤w) (n : ℕ) (hn : 0<n) :
    StrictMonoOn (positiveSeamLevel n w) (Ioo (0:ℝ) 1) := by
  intro k hk l hl hkl
  let A := fun x : ℝ => n*π+arctan (w/sqrt (1-x^2))
  have delta : 0<1-l^2 := by nlinarith [hl.1,hl.2]
  have ord : 1-l^2≤1-k^2 := by nlinarith [hk.1]
  have hpos := sqrt_pos.mpr delta
  have angles : A k ≤ A l := add_le_add_right (arctan_mono
    (div_le_div_of_nonneg_left hw hpos (sqrt_le_sqrt ord))) _
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have start : π/2≤A k := by
    dsimp [A];nlinarith [pi_pos,mul_le_mul_of_nonneg_right one pi_pos.le, arctan_nonneg.mpr (div_nonneg hw (sqrt_nonneg (1-k^2)))]
  have strict : StrictMonoOn (seamDrift (A k)) (Ioo (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    · intro x hx; exact (oscillating_seam_drift_rate hx start).1.continuousAt.continuousWithinAt
    · intro x hx; have r := oscillating_seam_drift_rate (interior_subset hx) start; rw [r.1.deriv];exact r.2
  have inc := (strict hk hl hkl).trans_le (drift_mono_amplitude hl angles)
  have corr : k*w/sqrt (1-k^2+w^2) ≤ l*w/sqrt (1-l^2+w^2) :=
    div_le_div₀ (mul_nonneg hl.1.le hw) (mul_le_mul_of_nonneg_right hkl.le hw)
      (sqrt_pos.mpr (by nlinarith [sq_nonneg w])) (sqrt_le_sqrt (by linarith))
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left inc (sqrt_pos.mpr (by positivity))) corr

/-- Both endpoint limits follow by comparison with the adjacent negative
branches. Reversing the rational correction costs at most 2k. -/
theorem oscillating_positive_limits {w : ℝ} (hw : 0≤w) (n : ℕ) (hn : 0<n) :
    Tendsto (positiveSeamLevel n w) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (positiveSeamLevel n w) (𝓝[<] 1) atTop := by
  have sandwich (k : ℝ) (hk : k∈Ioo (0:ℝ) 1) :
      adverseSeamLevel n w k ≤ positiveSeamLevel n w k ∧
      positiveSeamLevel n w k ≤ adverseSeamLevel (n+1) w k+2*k := by
    let a := arctan (w/sqrt (1-k^2))
    have ha : 0≤a := arctan_nonneg.mpr (div_nonneg hw (sqrt_nonneg _))
    have small : a<π/2 := arctan_lt_pi_div_two _
    have c := sqrt_nonneg (1+w^2)
    have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
    have lp : 0<sqrt (1-k^2+w^2) := sqrt_pos.mpr (by nlinarith [sq_nonneg w])
    have nn := div_nonneg (mul_nonneg hk.1.le hw) lp.le
    have cap : k*w/sqrt (1-k^2+w^2)≤k := (div_le_iff₀ lp).mpr
      (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (by linarith)) hk.1.le)
    have low := mul_le_mul_of_nonneg_left (drift_mono_amplitude hk
      (show n*π-a≤n*π+a by linarith)) c
    have high := mul_le_mul_of_nonneg_left (drift_mono_amplitude hk
      (show n*π+a≤((n+1:ℕ):ℝ)*π-a by push_cast;linarith)) c
    unfold positiveSeamLevel adverseSeamLevel
    dsimp [a] at low high
    constructor <;> linarith only [low,high,nn,cap]
  have lo := oscillating_adverse_limits hw n hn
  have hi := oscillating_adverse_limits hw (n+1) (by omega)
  constructor
  · have t : Tendsto (fun k : ℝ => 2*k) (𝓝[>] 0) (𝓝 0) := by
      have c : ContinuousAt (fun k : ℝ => 2*k) 0 := by fun_prop
      simpa using c.continuousWithinAt.tendsto (s:=Ioi 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo.1 (by simpa using hi.1.add t)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with k hk using (sandwich k hk).1
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with k hk using (sandwich k hk).2
  · apply tendsto_atTop_mono' _ _ lo.2
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk using (sandwich k hk).1

/-- The positive-branch scalar equation has one and only one modulus at every
positive level in every positive cell. -/
theorem oscillating_positive_unique_modulus {w v : ℝ} (hw : 0≤w) (hv : 0<v)
    (n : ℕ) (hn : 0<n) :
    ∃! k : ℝ, k∈Ioo (0:ℝ) 1 ∧ positiveSeamLevel n w k=v := by
  have limits := oscillating_positive_limits hw n hn
  have cont : ContinuousOn (positiveSeamLevel n w) (Ioo (0:ℝ) 1) := by
    intro k hk
    let A := fun x : ℝ => n*π+arctan (w/sqrt (1-x^2))
    have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
    have h : sqrt (1-k^2) ≠ 0 := (sqrt_pos.mpr delta).ne'
    have l : sqrt (1-k^2+w^2) ≠ 0 := (sqrt_pos.mpr (by nlinarith [sq_nonneg w])).ne'
    have a : ContinuousAt A k := by dsimp [A];fun_prop
    have pair := continuousAt_id.prodMk a
    have f := (hasStrictFDerivAt_firstIntegral k (A k) hk.1 hk.2).continuousAt.comp (f:=fun x => (x,A x)) pair
    have g := (hasStrictFDerivAt_secondIntegral k (A k) hk.1 hk.2).continuousAt.comp (f:=fun x => (x,A x)) pair
    apply ContinuousAt.continuousWithinAt
    exact ((((f.sub g).div continuousAt_id hk.1.ne').const_mul _).add
      ((continuousAt_id.mul_const w).div (by fun_prop) l))
  obtain ⟨k,hk,eq⟩ := isPreconnected_Ioo.intermediate_value_Ioi
    (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one))
    (le_principal_iff.mpr (Ioo_mem_nhdsLT zero_lt_one)) cont limits.1 limits.2 hv
  exact ⟨k,⟨hk,eq⟩, fun j hj => (oscillating_positive_increasing hw n hn).injOn hj.1 hk (hj.2.trans eq.symm)⟩

/-- A signed spatial parameter combines the two modulus equations. -/
theorem oscillating_signed_unique_modulus (s : ℝ) {v : ℝ} (hv : 0<v) (n : ℕ) (hn : 0<n) :
    ∃! k : ℝ, k∈Ioo (0:ℝ) 1 ∧ adverseSeamLevel n s k=v := by
  by_cases hs : 0≤s
  · exact oscillating_adverse_unique_modulus hs hv n hn
  · have eq : adverseSeamLevel n s = positiveSeamLevel n (-s) := by
      funext k
      simp only [adverseSeamLevel,positiveSeamLevel,neg_sq,neg_div,arctan_neg,mul_neg,sub_eq_add_neg]
    rw [eq]
    exact oscillating_positive_unique_modulus (by linarith) hv n hn

end JacobiConcrete.Winding
