import SE2Conjugate.PairSourceOrder

noncomputable section
namespace SE2Inverse.ComplementDrift
open Real Set Filter Topology JacobiConcrete PairOrder

def angle (r m : ℝ) := π - arcsin (sqrt (r/m))
def level (n : ℕ) (r m : ℝ) := sqrt (m-r) * periodDrift n (sqrt m) (angle r m)

theorem modulus {m : ℝ} (h : m ∈ Ioo (0:ℝ) 1) : sqrt m ∈ Ioo (0:ℝ) 1 :=
  ⟨sqrt_pos.mpr h.1, by simpa using sqrt_lt_sqrt h.1.le h.2⟩

theorem half_le (r m : ℝ) : π/2 ≤ angle r m := by
  unfold angle
  linarith [arcsin_le_pi_div_two (sqrt (r/m))]

theorem quarter_pos {k : ℝ} (hk : k ∈ Ioo 0 1) : 0 < arcDrift k (π/2) := by
  change 0 < K k-secondIntegral k (π/2)
  exact sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)

theorem quarter_le {m : ℝ} (n : ℕ) (r : ℝ) (hm : m ∈ Ioo (0:ℝ) 1) :
    arcDrift (sqrt m) (π/2) ≤ periodDrift n (sqrt m) (angle r m) := by
  have pos := quarter_pos (modulus hm)
  unfold periodDrift
  linarith [mul_nonneg (show 0 ≤ 2*(n:ℝ) by positivity) pos.le,
    arc_drift_angle_mono (modulus hm) (half_le r m)]

/-- On the complementary arc both the modulus and the full amplitude
increase. This yields strictness even for period zero. -/
theorem complementary_level_strictMono (n : ℕ) {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (level n r) (Ioo r 1) := by
  intro m hm p hp hmp
  have M := modulus (show m∈Ioo (0:ℝ) 1 from ⟨hr.trans hm.1,hm.2⟩)
  have P := modulus (show p∈Ioo (0:ℝ) 1 from ⟨hr.trans hp.1,hp.2⟩)
  have a : angle r m ≤ angle r p := by
    apply sub_le_sub_left
    exact arcsin_le_arcsin (sqrt_le_sqrt (div_le_div_of_nonneg_left hr.le (hr.trans hm.1) hmp.le))
  have k := sqrt_le_sqrt hmp.le
  have q := arc_drift_modulus_mono M P k (show (0:ℝ)≤π/2 by positivity)
  have b := (arc_drift_modulus_mono M P k (le_trans (by positivity) (half_le r m))).trans
    (arc_drift_angle_mono P a)
  have Q := add_le_add (mul_le_mul_of_nonneg_left q (show 0≤2*(n:ℝ) by positivity)) b
  have pos := (quarter_pos M).trans_le (quarter_le n r ⟨hr.trans hm.1,hm.2⟩)
  unfold level
  exact (mul_lt_mul_of_pos_right (sqrt_lt_sqrt (by linarith [hm.1]) (by linarith)) pos).trans_le
    (mul_le_mul_of_nonneg_left Q (sqrt_nonneg _))

end SE2Inverse.ComplementDrift
