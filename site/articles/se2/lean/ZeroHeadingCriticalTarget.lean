import SE2Conjugate.ZeroHeadingCriticalCount

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

/-- At K=2E the zero-amplitude point is the unique complementary minimum.
Its target has transverse and longitudinal half-coordinates hq and kq. -/
theorem critical_target_minimum {n k : ℝ} (hn : 1≤n) (hk : k∈Ioo (0:ℝ) 1)
    (crit : K k=2*Floquet.E k) :
    let q := 2*n*(K k-Floquet.E k)
    criticalAmplitude n k=0 ∧ criticalValue (k*q) n=sqrt (1-k^2)*q := by
  intro q
  have gp : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)
  have qp : 0<q := mul_pos (by linarith) gp
  have vp := mul_pos hk.1 qp
  have V : cellV n k 0=k*q := by simp [cellV,cellQ,speed,q,firstIntegral_zero,secondIntegral_zero]
  have zero : cellAlpha n k 0=0 := by
    simp [cellAlpha,cellQ,cellE,speed,firstIntegral_zero,secondIntegral_zero,crit]
    ring
  have spec := criticalAmplitude_spec hk hn
  have A := (real_cell_unique_root hk hn).unique
    ⟨Ioo_subset_Icc_self spec.1,spec.2⟩
    (show (0:ℝ)∈Icc (-(π/2)) π ∧ 0<cellV n k 0 ∧ cellAlpha n k 0=0 from
      ⟨⟨by linarith [pi_pos],pi_pos.le⟩,V.symm ▸ vp,zero⟩)
  have target : criticalTarget n k=k*q := by unfold criticalTarget;rw [A,V]
  have chosen : criticalModulusAt (k*q) n∈Ioo 0 1 ∧ criticalTarget n (criticalModulusAt (k*q) n)=k*q := by
    simp only [criticalModulusAt,dif_pos (show 0<k*q ∧ 1≤n from ⟨vp,hn⟩)]
    exact ((criticalTarget_range hn).surjOn vp).choose_spec
  have modEq := (criticalTarget_range hn).injOn chosen.1 hk (chosen.2.trans target.symm)
  refine ⟨A,?_⟩
  simp [criticalValue,criticalPointAt,modEq,A,cellU,cellQ,speed,firstIntegral_zero,secondIntegral_zero,q]

/-- At the critical-modulus target both indices equal n and the physical
winding-zero fiber contains precisely 4n−2 sources, for every sign choice. -/
theorem critical_target_physical_count {n : ℕ} (hn : 0<n) {k : ℝ}
    (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) {x y : ℝ} :
    let q := 2*(n:ℝ)*(K k-Floquet.E k)
    let u := |y|/2
    let v := |x|/2
    let r := sqrt (u^2+v^2)
    u=sqrt (1-k^2)*q → v=k*q →
    r/(2*(K (v/r)-Floquet.E (v/r)))=n ∧ inverseMaximum u v=n ∧
    {z | Winding.physicalWindingSource x y 0 0 z}.encard=((4*n-2:ℕ):ℕ∞) := by
  intro q u v r U V
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have gp : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)
  have qp : 0<q := mul_pos (by positivity) gp
  have hp : 0<sqrt (1-k^2) := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have up : 0<u := U ▸ mul_pos hp qp
  have vp : 0<v := V ▸ mul_pos hk.1 qp
  have rad : r=q := by
    change sqrt (u^2+v^2)=q
    rw [U,V,mul_pow (sqrt (1-k^2)) q,mul_pow k q,sq_sqrt (by nlinarith [hk.1,hk.2]),←add_mul]
    simp [sqrt_sq qp.le]
  have central : r/(2*(K (v/r)-Floquet.E (v/r)))=n := by
    rw [rad,V,mul_div_cancel_right₀ _ qp.ne']
    dsimp [q];field_simp
  have fold := (critical_target_minimum one hk crit).2
  change criticalValue (k*q) n=sqrt (1-k^2)*q at fold
  rw [←V,←U] at fold
  have hx : x≠0 := by intro e; simp [v,e] at vp
  have hy : y≠0 := by intro e; simp [u,e] at up
  exact ⟨central,inverse_maximum_at_threshold up vp one fold,
    critical_overlap_physical_count hx hy hn central fold⟩

end SE2Inverse.ZeroHeading
