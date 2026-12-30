import SE2Conjugate.RealCellMotion
noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology

/-- At small modulus the entire physical strip has bounded coordinate
before multiplication by k. This bound does not require a limit of the angle. -/
theorem criticalTarget_small_bound {k n : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n) (small : k≤1/2) :
    0<criticalTarget n k ∧ criticalTarget n k≤k*(1+2*(2*n*π+π)) := by
  let A := criticalAmplitude n k
  obtain ⟨strip,positive,_⟩ := criticalAmplitude_spec hk hn
  have speedBound (x : ℝ) : 1/2≤speed k x := by
    have nonneg := speed_pos k hk.1 hk.2 x
    have id := speed_sq k x hk.1 hk.2
    have trig := sin_sq_add_cos_sq x
    nlinarith [sq_nonneg (cos x),mul_nonneg (sq_nonneg k) (sq_nonneg (cos x)),sq_nonneg (sin x),
      mul_nonneg (sub_nonneg.mpr small) (show 0≤1/2+k by linarith [hk.1]),
      mul_nonneg (sq_nonneg k) (show 0≤1-sin x^2 by linarith [sq_nonneg (cos x)])]
  have first : Monotone (fun x => 2*x-firstIntegral k x) := by
    apply monotone_of_hasDerivAt_nonneg (fun x => ((hasDerivAt_id' x).const_mul 2).sub (hasDerivAt_firstIntegral k hk.1 hk.2 x))
    intro x; have := (div_le_iff₀ (speed_pos k hk.1 hk.2 x)).mpr (show 1≤2*speed k x by linarith [speedBound x])
    change 0≤2*1-1/speed k x; linarith
  have Kbound := first (show 0≤π/2 by linarith [pi_pos])
  change 2*0-firstIntegral k 0≤2*(π/2)-K k at Kbound
  rw [firstIntegral_zero] at Kbound
  have qMono : Monotone (cellQ n k) := monotone_of_hasDerivAt_nonneg
    (fun x => (real_cell_integral_rates hk n x).2.2.1)
    (fun x => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (speed_pos k hk.1 hk.2 x).le)
  have slope : Monotone (fun x => x-cellQ n k x) := by
    apply monotone_of_hasDerivAt_nonneg (fun x => (hasDerivAt_id' x).sub (real_cell_integral_rates hk n x).2.2.1)
    intro x
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (speed_pos k hk.1 hk.2 x)).mpr
    nlinarith [mul_nonneg (sq_nonneg k) (show 0≤1-sin x^2 by nlinarith [sin_sq_add_cos_sq x,sq_nonneg (cos x)]),
      mul_nonneg (sub_nonneg.mpr small) (show 0≤1/2+k by linarith [hk.1]),speedBound x]
  have ePos : 0<Floquet.E k := by simpa only [full_E] using (full k hk.1 hk.2).E_pos
  have q0 : cellQ n k 0=2*n*(K k-Floquet.E k) := by simp [cellQ,firstIntegral_zero,secondIntegral_zero]
  have step := slope pi_pos.le
  change 0-cellQ n k 0≤π-cellQ n k π at step
  rw [q0] at step
  have bound : cellQ n k A≤2*n*π+π := by
    have endBound := qMono strip.2.le
    nlinarith [mul_nonneg (show 0≤n by linarith) (show 0≤π-(K k-Floquet.E k) by linarith)]
  have qpos : 0<cellQ n k A := by
    have lower := real_cell_energy_floor hk hn strip.1.le
    by_cases h : 0≤A
    · have gap := (full k hk.1 hk.2).E_lt_K
      simp only [full_E,full_K] at gap
      have start : 0<cellQ n k 0 := q0 ▸ mul_pos (by linarith) (sub_pos.mpr gap)
      exact start.trans_le (qMono h)
    · have neg := lt_of_not_ge h
      have cp := cos_pos_of_mem_Ioo (show A∈Ioo (-(π/2)) (π/2) from ⟨strip.1,by linarith [pi_pos]⟩)
      have sp := sin_neg_of_neg_of_neg_pi_lt neg (by linarith [strip.1,pi_pos] : -π<A)
      have p := (mul_pos_iff_of_pos_left hk.1).mp positive
      change 0<sin A+cellQ n k A*cos A/speed k A at p
      have qc := (div_pos_iff_of_pos_right (speed_pos k hk.1 hk.2 A)).mp (show 0<cellQ n k A*cos A/speed k A by linarith)
      exact (mul_pos_iff_of_pos_right cp).mp qc
  refine ⟨positive,mul_le_mul_of_nonneg_left (add_le_add (sin_le_one A) ?_) hk.1.le⟩
  apply (div_le_iff₀ (speed_pos k hk.1 hk.2 A)).mpr
  calc cellQ n k A*cos A ≤ cellQ n k A*1 := mul_le_mul_of_nonneg_left (cos_le_one A) qpos.le
       _ ≤ 2*(2*n*π+π)*speed k A := by
         nlinarith [mul_nonneg (show 0≤2*n*π+π by linarith) (sub_nonneg.mpr (speedBound A))]

theorem criticalTarget_lower_limit {n : ℝ} (hn : 1≤n) :
    Tendsto (criticalTarget n) (𝓝[>] 0) (𝓝 0) := by
  have interval : ∀ᶠ k : ℝ in 𝓝[>] 0, k∈Ioo 0 (1/2) := Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)
  have bounds := interval.mono fun k h => criticalTarget_small_bound
    (show k∈Ioo 0 1 from ⟨h.1,by linarith [h.2]⟩) hn h.2.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (bounds.mono fun _ h => h.1.le) (bounds.mono fun _ h => h.2)
  simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).mul_const (1+2*(2*n*π+π))

theorem criticalTarget_upper_limit {n : ℝ} (hn : 1≤n) :
    Tendsto (criticalTarget n) (𝓝[<] 1) atTop := by
  have sq : Tendsto (fun k : ℝ => k^2) (𝓝[<] 1) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [Pi.pow_def] using ((continuousAt_id (x := (1:ℝ))).pow 2).continuousWithinAt (s:=Iio 1) |>.tendsto
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk
      exact show k^2<1 by nlinarith [hk.1,hk.2]
  have drift := Seam.drift_upper_limit.comp sq
  apply tendsto_atTop.mpr; intro M
  filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ)/2<1 by norm_num),
    drift.eventually_gt_atTop (4*(4*|M|+π+4))] with k band huge
  have hk : k∈Ioo 0 1 := ⟨by linarith [band.1],band.2⟩
  change 4*(K (√(k^2))-Floquet.E (√(k^2)))>_ at huge
  rw [sqrt_sq hk.1.le] at huge
  let A := criticalAmplitude n k
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec hk hn
  have inc : Monotone (fun x => x-secondIntegral k x) := by
    apply monotone_of_hasDerivAt_nonneg (fun x => (hasDerivAt_id' x).sub (hasDerivAt_secondIntegral k x))
    exact fun x => sub_nonneg.mpr (speed_le_one k x)
  have eBound := inc (show 0≤π/2 by linarith [pi_pos])
  change 0-secondIntegral k 0≤π/2-Floquet.E k at eBound
  rw [secondIntegral_zero] at eBound
  have neg : A<0 := (real_cell_root_location hk hn (Ioo_subset_Icc_self strip) positive zero).2.2.mpr (by linarith [abs_nonneg M,pi_pos])
  have above := (real_cell_negative_energy hk hn ⟨strip.1,neg⟩ positive zero).1
  have cp := cos_pos_of_mem_Ioo (show A∈Ioo (-(π/2)) (π/2) from ⟨strip.1,by linarith [pi_pos]⟩)
  have sn := sin_neg_of_neg_of_neg_pi_lt neg (by linarith [pi_pos,strip.1] : -π<A)
  change -(1/2)<sin A at above
  have cosBound : 1/2≤cos A := by nlinarith [sin_sq_add_cos_sq A,mul_nonneg (show 0≤sin A+1/2 by linarith) (show 0≤1/2-sin A by linarith)]
  have qMono : Monotone (cellQ n k) := monotone_of_hasDerivAt_nonneg
    (fun x => (real_cell_integral_rates hk n x).2.2.1)
    (fun x => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (speed_pos k hk.1 hk.2 x).le)
  have qFloor := qMono strip.1.le
  have negF : firstIntegral k (-(π/2))= -K k := by
    change (∫ x in (0:ℝ)..-(π/2), weight k x)= -(∫ x in (0:ℝ)..(π/2), weight k x)
    rw [←intervalIntegral.integral_symm]
    simpa [weight,speed] using (intervalIntegral.integral_comp_neg (f:=weight k) (a:=π/2) (b:=(0:ℝ))).symm
  have negE : secondIntegral k (-(π/2))= -Floquet.E k := by
    change (∫ x in (0:ℝ)..-(π/2), speed k x)= -(∫ x in (0:ℝ)..(π/2), speed k x)
    rw [←intervalIntegral.integral_symm]
    simpa [speed] using (intervalIntegral.integral_comp_neg (f:=speed k) (a:=π/2) (b:=(0:ℝ))).symm
  change 2*n*(K k-Floquet.E k)+firstIntegral k (-(π/2))-secondIntegral k (-(π/2))≤cellQ n k A at qFloor
  rw [negE] at qFloor
  have gap : 0≤K k-Floquet.E k := by linarith [abs_nonneg M,pi_pos]
  have qBig : 4*|M|+2<cellQ n k A := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) gap,pi_pos]
  have qPos : 0<cellQ n k A := by linarith [abs_nonneg M]
  have lower : cellQ n k A/2 ≤ cellQ n k A*cos A/speed k A := by
    apply (le_div_iff₀ (speed_pos k hk.1 hk.2 A)).mpr
    nlinarith [mul_nonneg qPos.le (sub_nonneg.mpr cosBound),mul_nonneg qPos.le (sub_nonneg.mpr (speed_le_one k A))]
  have large : 2*|M|≤sin A+cellQ n k A*cos A/speed k A := by linarith
  change M≤k*(sin A+cellQ n k A*cos A/speed k A)
  nlinarith [mul_nonneg hk.1.le (sub_nonneg.mpr large),mul_nonneg (sub_nonneg.mpr band.1.le) (abs_nonneg M),le_abs_self M]

/-- Each positive target selects exactly one critical modulus. -/
theorem criticalTarget_range {n : ℝ} (hn : 1≤n) :
    BijOn (criticalTarget n) (Ioo 0 1) (Ioi 0) := by
  refine ⟨fun k hk => (criticalAmplitude_spec hk hn).2.1,(criticalTarget_strictMono hn).injOn,?_⟩
  exact isPreconnected_Ioo.intermediate_value_Ioi (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one))
    (le_principal_iff.mpr (Ioo_mem_nhdsLT zero_lt_one))
    (fun k hk => (critical_root_rates hk hn).2.continuousAt.continuousWithinAt)
    (criticalTarget_lower_limit hn) (criticalTarget_upper_limit hn)

end SE2Inverse.ZeroHeading
