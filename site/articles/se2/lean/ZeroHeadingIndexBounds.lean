import SE2Conjugate.CentralOverlap
import SE2Conjugate.ZeroHeadingFarField

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

/-- The common central source realizes the lower bound on the supremum. -/
theorem inverse_maximum_central_le {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    let ρ := sqrt (u^2+v^2)
    ρ/(2*(K (v/ρ)-Floquet.E (v/ρ))) ≤ inverseMaximum u v := by
  obtain ⟨hk,_,val⟩ := central_left_index hu hv
  obtain ⟨B,hB⟩ := complementary_index_bounded hu hv true
  apply le_csSup (s := complementaryIndex true u v '' inverseModuli u v)
  · exact ⟨B,fun _ ⟨k,ad,eq⟩ => eq ▸ (le_abs_self _).trans (hB k ad.1 ad.2)⟩
  · exact ⟨_,hk,val⟩

private theorem radius_cap {k u v : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hv : 0<v)
    {n A : ℝ} (U : cellU n k A=u) (V : cellV n k A=v) :
    cellQ n k A ≤ sqrt (u^2+v^2)+1 := by
  let ρ := sqrt (u^2+v^2)
  have rs : ρ^2=u^2+v^2 := sq_sqrt (by positivity)
  have rp : 0≤ρ := sqrt_nonneg _
  have vr : v≤ρ := by nlinarith [sq_nonneg u]
  have low := mul_le_mul_of_nonneg_left (neg_one_le_sin A) hk.1.le
  have high := mul_le_mul_of_nonneg_left (sin_le_one A) hk.1.le
  have Vsq := sq_le_sq' (show -(v+1)≤v-k*sin A by nlinarith [hk.2])
    (show v-k*sin A≤v+1 by nlinarith [hk.2])
  have id := real_cell_radius_identity hk n A
  rw [U,V] at id
  change _ ≤ ρ+1
  nlinarith

/-- All-radius upper bound for the actual inverse maximum on an off-axis target. -/
theorem inverse_maximum_radius_cap {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    let ρ := sqrt (u^2+v^2)
    let k₀ := sqrt (thresholdSquared u v)
    inverseMaximum u v ≤ (ρ+1)/(2*(K k₀-Floquet.E k₀))+1 := by
  intro ρ k₀
  obtain ⟨pos,lt,_⟩ := threshold_quadratic hu hv
  have ksq : k₀^2=thresholdSquared u v := sq_sqrt pos.le
  have h₀ : k₀∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr pos,by nlinarith⟩
  have g : 0<K k₀-Floquet.E k₀ := sub_pos.mpr (by simpa only [full_K,full_E] using (full k₀ h₀.1 h₀.2).E_lt_K)
  let M := inverseMaximum u v
  have rp : 0≤ρ := sqrt_nonneg _
  by_cases hm : 1≤M
  · let p := criticalPointAt v M
    obtain ⟨hk,strip,V⟩ := (fixed_target_global_minimum hm hv).1
    have U := (inverse_maximum_comparison hu hv hm).2.1.mp (rfl : M=inverseMaximum u v)
    change cellU M p.1 p.2=u at U
    change cellV M p.1 p.2=v at V
    have hp : 0 < sqrt (1-p.1^2) := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
    have ang := (eliminate_displacement (A:=p.2) hp hk.1 (speed_pos _ hk.1 hk.2 _)).mp
      (show ∃ q : ℝ, u=_ ∧ v=_ from ⟨cellQ M p.1 p.2,U.symm,V.symm⟩)
    have ad := (exact_threshold hu hv hk.1 hk.2).mp ⟨p.2,ang⟩
    change thresholdSquared u v≤p.1^2 at ad
    have ord := sqrt_le_iff.mpr ⟨hk.1.le,ad⟩
    have mono : StrictMonoOn Floquet.length (Ioo 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
      · exact fun x hx => (Floquet.length_derivative hx).1.continuousAt.continuousWithinAt
      · exact fun x hx => (Floquet.length_derivative (interior_subset hx)).2
    have G := mono.monotoneOn h₀ hk ord
    change 4*(K k₀-Floquet.E k₀) ≤ 4*(K p.1-Floquet.E p.1) at G
    have drift := real_cell_drift_floor hk M strip.1
    have cap := radius_cap hk hv U V
    change cellQ M p.1 p.2 ≤ ρ+1 at cap
    have q := mul_le_mul_of_nonneg_left (by linarith only [G] : K k₀-Floquet.E k₀ ≤ K p.1-Floquet.E p.1)
      (by linarith : 0≤2*M-1)
    change M ≤ _
    apply (sub_le_iff_le_add).mp
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [q.trans (drift.trans cap),g]
  · have H : 0 ≤ (ρ+1)/(2*(K k₀-Floquet.E k₀)) := by positivity
    change M≤_
    linarith

end SE2Inverse.ZeroHeading
