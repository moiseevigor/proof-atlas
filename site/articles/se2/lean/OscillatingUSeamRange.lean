import SE2Conjugate.OscillatingUSeamBound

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

/-- Limits of the negative branch on the open modulus interval. -/
theorem oscillating_adverse_limits {w : ℝ} (hw : 0≤w) (n : ℕ) (hn : 0<n) :
    Tendsto (adverseSeamLevel n w) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (adverseSeamLevel n w) (𝓝[<] 1) atTop := by
  let C := sqrt (1+w^2)
  let A := fun k : ℝ => n*π-arctan (w/sqrt (1-k^2))
  have cp : 0<C := sqrt_pos.mpr (by positivity)
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have angles (k : ℝ) : π/2≤A k ∧ A k≤n*π := by
    dsimp [A]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right one pi_pos.le,arctan_lt_pi_div_two (w/sqrt (1-k^2))]
    · exact sub_le_self _ (arctan_nonneg.mpr (div_nonneg hw (sqrt_nonneg _)))
  have corr (k : ℝ) (hk : k∈Ioo (0:ℝ) 1) :
      k*w/sqrt (1-k^2+w^2)∈Icc 0 k := by
    have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
    have lp : 0<sqrt (1-k^2+w^2) := sqrt_pos.mpr (by nlinarith [sq_nonneg w])
    exact ⟨div_nonneg (mul_nonneg hk.1.le hw) lp.le, (div_le_iff₀ lp).mpr (mul_le_mul_of_nonneg_left
      (le_sqrt_of_sq_le (by linarith)) hk.1.le)⟩
  have lower (k : ℝ) (hk : k∈Ioo (0:ℝ) 1) : C*H k-k ≤ adverseSeamLevel n w k := by
    have h := mul_le_mul_of_nonneg_left (drift_mono_amplitude hk (angles k).1) cp.le
    exact sub_le_sub h (corr k hk).2
  constructor
  · have upper (k : ℝ) (hk : k∈Ioo (0:ℝ) (1/2)) : adverseSeamLevel n w k ≤ C*(n*π*(2*k)) := by
      have dom : k∈Ioo (0:ℝ) 1 := ⟨hk.1,by linarith [hk.2]⟩
      have len : 0 ≤ (n:ℝ)*π := by positivity
      have bound := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) len
        (f:=fun t => k^2*sin t^2/speed k t)
        ((Continuous.div (by fun_prop) (speed_continuous k) (fun t => (speed_pos k dom.1 dom.2 t).ne')).intervalIntegrable _ _)
        (g:=fun _ => 2*k^2) intervalIntegrable_const (fun t _ => by
          apply (div_le_iff₀ (speed_pos k dom.1 dom.2 t)).mpr
          have half : (1:ℝ)/2 ≤ sqrt (1-(1/2:ℝ)^2) := by apply le_sqrt_of_sq_le; norm_num
          have sp := half.trans (speed_lower k (1/2) t hk.1 hk.2 (by norm_num))
          nlinarith [mul_le_mul_of_nonneg_left sp (sq_nonneg k), mul_le_mul_of_nonneg_left (sin_sq_le_one t) (sq_nonneg k)])
      rw [←arc_density dom,arcDisplacement] at bound
      simp only [firstIntegral_zero,secondIntegral_zero,sub_zero,intervalIntegral.integral_const,smul_eq_mul] at bound
      have h : seamDrift (n*π) k ≤ n*π*(2*k) := (div_le_iff₀ dom.1).mpr (by nlinarith only [bound])
      exact (sub_le_self _ (corr k dom).1).trans (mul_le_mul_of_nonneg_left
        ((drift_mono_amplitude dom (angles k).2).trans h) cp.le)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun k => C*H k-k) (h:=fun k => C*(n*π*(2*k))) _ _
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with k hk using lower k hk
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with k hk using upper k hk
    · simpa using (radius_at_zero.const_mul C).sub (continuous_id.continuousWithinAt.tendsto (x:=0) (s:=Ioi 0))
    · have h : ContinuousAt (fun k : ℝ => C*(n*π*(2*k))) 0 := by fun_prop
      simpa using h.continuousWithinAt.tendsto (s:=Ioi 0)
  · apply tendsto_atTop_mono' _ (f₁:=fun k => C*H k+(-1)) _ ((radius_at_one.const_mul_atTop cp).atTop_add (tendsto_const_nhds (x:=(-1:ℝ))))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk
    simpa [sub_eq_add_neg] using (sub_le_sub_left hk.2.le _).trans (lower k hk)

/-- The adverse scalar equation has one and only one modulus at every
positive level in every positive cell. -/
theorem oscillating_adverse_unique_modulus {w v : ℝ} (hw : 0≤w) (hv : 0<v)
    (n : ℕ) (hn : 0<n) :
    ∃! k : ℝ, k∈Ioo (0:ℝ) 1 ∧ adverseSeamLevel n w k=v := by
  have limits := oscillating_adverse_limits hw n hn
  have cont : ContinuousOn (adverseSeamLevel n w) (Ioo (0:ℝ) 1) := by
    intro k hk
    let A := fun x : ℝ => n*π-arctan (w/sqrt (1-x^2))
    have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
    have h : sqrt (1-k^2) ≠ 0 := (sqrt_pos.mpr delta).ne'
    have l : sqrt (1-k^2+w^2) ≠ 0 := (sqrt_pos.mpr (by nlinarith [sq_nonneg w])).ne'
    have a : ContinuousAt A k := by dsimp [A];fun_prop
    have pair := continuousAt_id.prodMk a
    have f := (hasStrictFDerivAt_firstIntegral k (A k) hk.1 hk.2).continuousAt.comp (f:=fun x => (x,A x)) pair
    have g := (hasStrictFDerivAt_secondIntegral k (A k) hk.1 hk.2).continuousAt.comp (f:=fun x => (x,A x)) pair
    apply ContinuousAt.continuousWithinAt
    exact ((((f.sub g).div continuousAt_id hk.1.ne').const_mul _).sub
      ((continuousAt_id.mul_const w).div (by fun_prop) l))
  obtain ⟨k,hk,eq⟩ := isPreconnected_Ioo.intermediate_value_Ioi
    (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one))
    (le_principal_iff.mpr (Ioo_mem_nhdsLT zero_lt_one)) cont limits.1 limits.2 hv
  exact ⟨k,⟨hk,eq⟩, fun j hj => (oscillating_adverse_level_increasing hw n hn).injOn hj.1 hk (hj.2.trans eq.symm)⟩

end JacobiConcrete.Winding
