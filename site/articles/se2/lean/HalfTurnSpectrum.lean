import SE2Conjugate.CriticalModulus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

abbrev E (k : ℝ) := secondIntegral k (π/2)
def H (k : ℝ) := (K k-E k)/k
def slope (k : ℝ) := (E k/(k*(1-k^2))-K k/k)/k

theorem modulus_rates {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    HasDerivAt H (slope k) k ∧ HasDerivAt K (k*slope k) k ∧ HasDerivAt E (-H k) k := by
  have Kd := hasDerivAt_K k hk.1 hk.2
  have Ed := hasDerivAt_completeSecond k hk.1 hk.2
  have d : 1-k^2 ≠ 0 := by nlinarith [hk.1,hk.2]
  constructor
  · apply (((Kd.sub Ed).div (hasDerivAt_id' k) hk.1.ne')).congr_deriv
    unfold slope E
    simp only [Pi.sub_apply]
    field_simp [hk.1.ne',d]; ring
  constructor
  · apply Kd.congr_deriv
    unfold slope E; field_simp [hk.1.ne']
  · apply Ed.congr_deriv
    unfold H E; ring

theorem slope_pos {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) : 0 < slope k := by
  have D : HasDerivAt K (∫ t in (0:ℝ)..π/2, weightModulus k t) k :=
    hasDerivAt_firstIntegral_modulus_integral k _ hk.1 hk.2
  have I : 0 < ∫ t in (0:ℝ)..π/2, weightModulus k t := by
    apply intervalIntegral.integral_pos (by positivity) (weightModulus_continuous k hk.1 hk.2).continuousOn
    · intro t _; exact div_nonneg (mul_nonneg hk.1.le (sq_nonneg _)) (pow_nonneg (speed_pos k hk.1 hk.2 t).le 3)
    · refine ⟨π/2,⟨by positivity,le_rfl⟩,?_⟩
      unfold weightModulus; rw [sin_pi_div_two,one_pow,mul_one]; exact div_pos hk.1 (pow_pos (speed_pos k hk.1 hk.2 _) 3)
  have eq := D.unique (modulus_rates hk).2.1
  exact pos_of_mul_pos_right (eq ▸ I) hk.1.le

theorem radius_strictMono : StrictMonoOn H (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun k hk => (modulus_rates hk).1.continuousAt.continuousWithinAt
  · intro k hk; rw [(modulus_rates (interior_subset hk)).1.deriv]; exact slope_pos (interior_subset hk)

private theorem H_pos {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) : 0 < H k := by
  exact div_pos (sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)) hk.1

theorem energy_strictAnti : StrictAntiOn E (Ioo (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun k hk => (modulus_rates hk).2.2.continuousAt.continuousWithinAt
  · intro k hk; rw [(modulus_rates (interior_subset hk)).2.2.deriv]; exact neg_neg_of_pos (H_pos (interior_subset hk))

theorem energy_bounds {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) : 1<E k ∧ E k<π/2 := by
  have l : k/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hk.1],by linarith [hk.2]⟩
  have r : (k+1)/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hk.1],by linarith [hk.2]⟩
  constructor
  · exact (completeSecond_ge_one r).trans_lt (energy_strictAnti hk r (by linarith [hk.2]))
  · apply (energy_strictAnti l hk (by linarith [hk.1])).trans_le
    have B : ∀ t : ℝ, speed (k/2) t ≤ 1 := by
      intro t; apply Real.sqrt_le_iff.mpr
      exact ⟨zero_le_one,by nlinarith [mul_nonneg (sq_nonneg (k/2)) (sq_nonneg (sin t))]⟩
    have I := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0:ℝ)) (b := π/2)
      (by positivity) ((speed_continuous (k/2)).intervalIntegrable _ _) (g := fun _ => (1:ℝ))
      intervalIntegrable_const (fun t _ => B t)
    simpa [E,secondIntegral] using I

/-- The travel time is the tangent-line value of the complete second
integral at the modulus selected by the radius. -/
theorem time_identity {R a k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (radius : R=2*a*H k) :
    2*a*K k=R*k+2*a*E k := by
  rw [radius]; unfold H; field_simp [hk.1.ne']; ring

/-- Strict concavity in the modulus: both endpoint slopes strictly bound
every nontrivial secant. -/
theorem energy_secant {j k : ℝ} (hj : j ∈ Ioo (0:ℝ) 1) (hk : k ∈ Ioo (0:ℝ) 1) (hjk : j<k) :
    -H k*(k-j)<E k-E j ∧ E k-E j < -H j*(k-j) := by
  have within : Icc j k ⊆ Ioo (0:ℝ) 1 := fun _ h => ⟨hj.1.trans_le h.1,h.2.trans_lt hk.2⟩
  obtain ⟨c,hc,D⟩ := exists_hasDerivAt_eq_slope E (fun x => -H x) hjk
    (fun x hx => (modulus_rates (within hx)).2.2.continuousAt.continuousWithinAt)
    (fun x hx => (modulus_rates (within (Ioo_subset_Icc_self hx))).2.2)
  have hc' := within (Ioo_subset_Icc_self hc)
  have eq := (eq_div_iff (sub_ne_zero.mpr hjk.ne')).mp D
  rw [←eq]
  exact ⟨mul_lt_mul_of_pos_right (neg_lt_neg (radius_strictMono hc' hk hc.2)) (sub_pos.mpr hjk),
    mul_lt_mul_of_pos_right (neg_lt_neg (radius_strictMono hj hc' hc.1)) (sub_pos.mpr hjk)⟩

theorem pair_gap_sandwich {R a b k j : ℝ} (ha : 0<a) (hab : a<b)
    (hk : k ∈ Ioo (0:ℝ) 1) (hj : j ∈ Ioo (0:ℝ) 1)
    (ra : R=2*a*H k) (rb : R=2*b*H j) :
    2*(b-a)*E k < 2*b*K j-2*a*K k ∧ 2*b*K j-2*a*K k < 2*(b-a)*E j := by
  have hjk : j<k := by
    by_contra! h
    have Hle := radius_strictMono.monotoneOn hk hj h
    have L := mul_le_mul_of_nonneg_left Hle ha.le
    have G := mul_lt_mul_of_pos_right hab (H_pos hj)
    nlinarith
  obtain ⟨lo,hi⟩ := energy_secant hj hk hjk
  rw [time_identity hj rb,time_identity hk ra]
  constructor
  · have S := mul_lt_mul_of_pos_left hi (show 0<2*b by linarith)
    rw [rb]; nlinarith only [S]
  · have S := mul_lt_mul_of_pos_left lo (show 0<2*a by linarith)
    rw [ra]; nlinarith only [S]

theorem consecutive_gap_bounds {R a k j : ℝ} (ha : 0<a)
    (hk : k ∈ Ioo (0:ℝ) 1) (hj : j ∈ Ioo (0:ℝ) 1)
    (ra : R=2*a*H k) (rb : R=2*(a+2)*H j) :
    4 < 2*(a+2)*K j-2*a*K k ∧ 2*(a+2)*K j-2*a*K k < 2*π := by
  obtain ⟨L,U⟩ := pair_gap_sandwich ha (by linarith : a<a+2) hk hj ra rb
  constructor <;> linarith [(energy_bounds hk).1,(energy_bounds hj).2]

theorem consecutive_gaps_increase {R a k j i : ℝ} (ha : 0<a)
    (hk : k ∈ Ioo (0:ℝ) 1) (hj : j ∈ Ioo (0:ℝ) 1) (hi : i ∈ Ioo (0:ℝ) 1)
    (r₀ : R=2*a*H k) (r₁ : R=2*(a+2)*H j) (r₂ : R=2*(a+2+2)*H i) :
    2*(a+2)*K j-2*a*K k < 2*(a+2+2)*K i-2*(a+2)*K j := by
  have U := (pair_gap_sandwich ha (by linarith : a<a+2) hk hj r₀ r₁).2
  have L := (pair_gap_sandwich (by linarith : 0<a+2) (by linarith : a+2<a+2+2) hj hi r₁ r₂).1
  linarith

theorem radius_integral {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    H k=∫ t in (0:ℝ)..π/2, k*sin t^2/speed k t := by
  have eq := (modulus_rates hk).2.2.unique
    (hasDerivAt_secondIntegral_modulus_integral k (π/2) hk.1 hk.2)
  have f : speedModulus k = fun t => -(k*sin t^2/speed k t) := by
    funext t; unfold speedModulus; ring
  rw [f,intervalIntegral.integral_neg] at eq
  exact neg_injective eq

open Filter
open scoped Topology

theorem radius_at_zero : Tendsto H (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have upper : ∀ᶠ k : ℝ in 𝓝[>] 0, H k ≤ k*π := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with k hk
    have dom : k∈Ioo (0:ℝ) 1 := ⟨hk.1,by linarith [hk.2]⟩
    rw [radius_integral dom]
    have cont : Continuous (fun t => k*sin t^2/speed k t) :=
      (continuous_const.mul (continuous_sin.pow 2)).div (speed_continuous k)
        (fun t => (speed_pos k dom.1 dom.2 t).ne')
    have I := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0:ℝ)) (b := π/2)
      (by positivity) (cont.intervalIntegrable _ _) (g := fun _ => 2*k) intervalIntegrable_const
      (fun t _ => by
        apply (div_le_iff₀ (speed_pos k dom.1 dom.2 t)).mpr
        have sp := speed_lower k (1/2) t hk.1 hk.2 (by norm_num)
        have base : (1:ℝ)/2 ≤ sqrt (1-(1/2:ℝ)^2) := by
          apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr; norm_num
        have h1 := mul_le_mul_of_nonneg_left (base.trans sp) hk.1.le
        have h2 := mul_le_mul_of_nonneg_left (sin_sq_le_one t) hk.1.le
        linarith)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at I
    linarith only [I]
  apply squeeze_zero' _ upper
  · have C : ContinuousAt (fun t : ℝ => t*π) 0 := by fun_prop
    simpa only [zero_mul] using C.continuousWithinAt.tendsto (s := Ioi 0)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with k hk using (H_pos hk).le

theorem radius_at_one : Tendsto H (𝓝[<] (1:ℝ)) atTop := by
  let G := fun k : ℝ => normalizedGap k - log (1-k)/2
  have hz : Tendsto (fun k : ℝ => 1-k) (𝓝[<] (1:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have C : ContinuousAt (fun k : ℝ => 1-k) 1 := by fun_prop
      simpa only [sub_self] using C.continuousWithinAt.tendsto (s := Iio 1)
    · filter_upwards [self_mem_nhdsWithin] with k hk using sub_pos.mpr (show k<1 from hk)
  have L := tendsto_log_nhdsGT_zero.comp hz
  apply tendsto_atTop.mpr
  intro A
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1/2:ℝ)<1),L.eventually_lt_atBot (-2*(A+G (1/2)))] with k hk hlog
  have dom : k∈Ioo (0:ℝ) 1 := ⟨by linarith [hk.1],hk.2⟩
  have B := shiftedGap_antitone (show (1/2:ℝ)∈Ioo 0 1 by constructor <;> norm_num) dom hk.1.le
  change normalizedGap k-log (1-k)/2 ≤ G (1/2) at B
  change log (1-k)<_ at hlog
  have eq : H k+normalizedGap k=E k/k := by unfold H normalizedGap E; ring
  have pos := div_pos (lt_trans zero_lt_one (energy_bounds dom).1) dom.1
  linarith

theorem radius_bijection : BijOn H (Ioo (0:ℝ) 1) (Ioi 0) := by
  refine ⟨fun _ h => H_pos h,radius_strictMono.injOn,?_⟩
  exact isPreconnected_Ioo.intermediate_value_Ioi (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one))
    (le_principal_iff.mpr (Ioo_mem_nhdsLT zero_lt_one))
    (fun k hk => (modulus_rates hk).1.continuousAt.continuousWithinAt) radius_at_zero radius_at_one

theorem unique_modulus {R a : ℝ} (hr : 0<R) (ha : 0<a) :
    ∃! k : ℝ, k∈Ioo (0:ℝ) 1 ∧ R=2*a*H k := by
  have den : 0<2*a := by positivity
  obtain ⟨k,hk,eq⟩ := radius_bijection.surjOn (div_pos hr den : R/(2*a)∈Ioi 0)
  refine ⟨k,⟨hk,?_⟩,?_⟩
  · rw [eq]; field_simp
  · intro j hj
    apply radius_bijection.injOn hj.1 hk
    rw [eq,hj.2]; field_simp

end JacobiConcrete.HalfTurn
