import SE2Conjugate.HalfTurnSpectrum
import Mathlib.Analysis.Calculus.Deriv.Inverse

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

theorem energy_at_one : E 1 = 1 := by
  have eq : ∀ t ∈ Icc (0:ℝ) (π/2), speed 1 t = cos t := by
    intro t ht
    have nonneg := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [ht.1,pi_pos],ht.2⟩)
    unfold speed
    rw [show 1-(1:ℝ)^2*sin t^2=cos t^2 by nlinarith [sin_sq_add_cos_sq t],sqrt_sq nonneg]
  unfold E secondIntegral
  rw [intervalIntegral.integral_congr (fun t ht => eq t (by rwa [uIcc_of_le (by positivity : (0:ℝ)≤π/2)] at ht))]
  simp

/-- The tangent at any interior modulus strictly exceeds the endpoint value at one. -/
theorem energy_tangent_at_one {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    1 < E k - H k*(1-k) := by
  have cont : Continuous E := secondIntegral_joint_continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨c,hc,D⟩ := exists_hasDerivAt_eq_slope E (fun x => -H x) hk.2 cont.continuousOn
    (fun x hx => (modulus_rates ⟨hk.1.trans hx.1,hx.2⟩).2.2)
  have hc' : c ∈ Ioo (0:ℝ) 1 := ⟨hk.1.trans hc.1,hc.2⟩
  have eq := (eq_div_iff (sub_ne_zero.mpr hk.2.ne')).mp D
  rw [energy_at_one] at eq
  have lt := mul_lt_mul_of_pos_right (radius_strictMono hk hc' hc.1) (sub_pos.mpr hk.2)
  linarith

theorem time_offset_bounds {R a k : ℝ} (ha : 0<a) (hk : k ∈ Ioo (0:ℝ) 1)
    (radius : R=2*a*H k) : R+2*a < 2*a*K k ∧ 2*a*K k < R+a*π := by
  rw [time_identity hk radius]
  have hr : 0<R := by
    rw [radius]; apply mul_pos (by positivity)
    exact div_pos (sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)) hk.1
  constructor
  · have L := mul_lt_mul_of_pos_left (energy_tangent_at_one hk) (show 0<2*a by positivity)
    rw [radius]; nlinarith only [L]
  · have U := mul_lt_mul_of_pos_left (energy_bounds hk).2 (show 0<2*a by positivity)
    nlinarith only [U,mul_lt_mul_of_pos_left hk.2 hr]

open Filter
open scoped Topology

/-- Inverse of the normalized radius, used only at positive arguments. -/
def modulus (x : ℝ) := Function.invFunOn H (Ioo (0:ℝ) 1) x

theorem modulus_spec {x : ℝ} (hx : 0<x) : modulus x ∈ Ioo (0:ℝ) 1 ∧ H (modulus x)=x := by
  obtain ⟨k,hk,h⟩ := radius_bijection.surjOn (show x ∈ Ioi 0 from hx)
  exact ⟨Function.invFunOn_mem ⟨k,hk,h⟩,Function.invFunOn_eq ⟨k,hk,h⟩⟩

private theorem modulus_cont {x : ℝ} (hx : 0<x) : ContinuousAt modulus x := by
  obtain ⟨hk,eq⟩ := modulus_spec hx
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨j,hj,hjk⟩ := exists_between (max_lt hl hk.1)
    have jdom : j ∈ Ioo (0:ℝ) 1 := ⟨(le_max_right _ _).trans_lt hj,hjk.trans hk.2⟩
    have low := radius_strictMono jdom hk hjk
    rw [eq] at low
    filter_upwards [lt_mem_nhds low,lt_mem_nhds hx] with y hy hy0
    exact ((le_max_left _ _).trans_lt hj).trans ((radius_strictMono.lt_iff_lt jdom (modulus_spec hy0).1).mp (by rwa [(modulus_spec hy0).2]))
  · intro u hu
    obtain ⟨j,hkj,hj⟩ := exists_between (lt_min hu hk.2)
    have jdom : j ∈ Ioo (0:ℝ) 1 := ⟨hk.1.trans hkj,hj.trans_le (min_le_right _ _)⟩
    have high := radius_strictMono hk jdom hkj
    rw [eq] at high
    filter_upwards [gt_mem_nhds high,lt_mem_nhds hx] with y hy hy0
    exact ((radius_strictMono.lt_iff_lt (modulus_spec hy0).1 jdom).mp (by rwa [(modulus_spec hy0).2])).trans (hj.trans_le (min_le_left _ _))

theorem modulus_rate {x : ℝ} (hx : 0<x) :
    HasDerivAt modulus (slope (modulus x))⁻¹ x := by
  have hk := (modulus_spec hx).1
  apply HasDerivAt.of_local_left_inverse (modulus_cont hx) (modulus_rates hk).1 (slope_pos hk).ne'
  filter_upwards [lt_mem_nhds hx] with y hy using (modulus_spec hy).2

def pairTime (a R : ℝ) := 2*a*K (modulus (R/(2*a)))

theorem pairTime_radial_rate {R a : ℝ} (hr : 0<R) (ha : 0<a) :
    HasDerivAt (pairTime a) (modulus (R/(2*a))) R := by
  have den : 0<2*a := by positivity
  have hx := div_pos hr den
  have hk := (modulus_spec hx).1
  have d := ((((modulus_rates hk).2.1.comp _ (modulus_rate hx)).comp R ((hasDerivAt_id' R).div_const (2*a))).const_mul (2*a))
  apply d.congr_deriv
  field_simp [den.ne',(slope_pos hk).ne']

theorem gap_strictAnti_radius {a b : ℝ} (ha : 0<a) (hab : a<b) :
    StrictAntiOn (fun R => pairTime b R-pairTime a R) (Ioi 0) := by
  have hb := ha.trans hab
  have D := fun R (h : 0<R) => (pairTime_radial_rate h hb).sub (pairTime_radial_rate h ha)
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun R h => (D R h).continuousAt.continuousWithinAt
  · intro R h
    have hr : 0<R := interior_subset h
    change deriv (pairTime b - pairTime a) R < 0
    rw [(D R hr).deriv]
    have x := modulus_spec (div_pos hr (show 0<2*a by positivity))
    have y := modulus_spec (div_pos hr (show 0<2*b by positivity))
    apply sub_neg.mpr
    apply (radius_strictMono.lt_iff_lt y.1 x.1).mp
    rw [x.2,y.2]
    exact div_lt_div_of_pos_left hr (by positivity) (by linarith)

theorem modulus_at_infinity : Tendsto modulus atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨j,hj,h1⟩ := exists_between (max_lt hl (zero_lt_one : (0:ℝ)<1))
    have jd : j ∈ Ioo (0:ℝ) 1 := ⟨(le_max_right _ _).trans_lt hj,h1⟩
    filter_upwards [eventually_gt_atTop (H j), eventually_gt_atTop (0:ℝ)] with x hx h0
    exact ((le_max_left _ _).trans_lt hj).trans ((radius_strictMono.lt_iff_lt jd (modulus_spec h0).1).mp (by rwa [(modulus_spec h0).2]))
  · intro u hu
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using (modulus_spec hx).1.2.trans hu

theorem modulus_at_origin : Tendsto modulus (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [self_mem_nhdsWithin] with x hx using hl.trans (modulus_spec (show 0<x from hx)).1.1
  · intro u hu
    obtain ⟨j,hj,h1⟩ := exists_between (lt_min hu (zero_lt_one : (0:ℝ)<1))
    have jd : j ∈ Ioo (0:ℝ) 1 := ⟨hj,h1.trans_le (min_le_right _ _)⟩
    have pos : 0 < H j := div_pos (sub_pos.mpr (by simpa only [full_K,full_E] using (full j jd.1 jd.2).E_lt_K)) jd.1
    filter_upwards [Ioo_mem_nhdsGT pos] with x hx
    exact ((radius_strictMono.lt_iff_lt (modulus_spec hx.1).1 jd).mp (by rw [(modulus_spec hx.1).2]; exact hx.2 )).trans (h1.trans_le (min_le_left _ _))

private theorem selected_gap_bounds {R a : ℝ} (hr : 0<R) (ha : 0<a) :
    4*E (modulus (R/(2*a))) ≤ pairTime (a+2) R - pairTime a R ∧
    pairTime (a+2) R - pairTime a R ≤ 4*E (modulus (R/(2*(a+2)))) := by
  have B := fun b (hb : 0<b) => modulus_spec (div_pos hr (show 0<2*b by positivity))
  have eq := fun b (hb : 0<b) => (show R=2*b*H (modulus (R/(2*b))) by rw [(B b hb).2]; field_simp)
  have hp : 0<a+2 := by linarith
  have G := pair_gap_sandwich ha (by linarith : a<a+2) (B _ ha).1 (B _ hp).1 (eq _ ha) (eq _ hp)
  unfold pairTime; constructor <;> linarith [G.1,G.2]

theorem gap_limit_radius {a : ℝ} (ha : 0<a) :
    Tendsto (fun R => pairTime (a+2) R-pairTime a R) atTop (𝓝 4) := by
  have C : Continuous E := secondIntegral_joint_continuous.comp (continuous_id.prodMk continuous_const)
  have L (b : ℝ) (hb : 0<b) : Tendsto (fun R : ℝ => 4*E (modulus (R/(2*b)))) atTop (𝓝 4) := by
    have M := modulus_at_infinity.comp (tendsto_id.atTop_div_const (show 0<2*b by positivity))
    simpa only [energy_at_one,mul_one,Function.comp_apply,id_eq] using (tendsto_const_nhds (x := (4:ℝ))).mul (C.continuousAt.tendsto.comp M)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (L a ha) (L (a+2) (by linarith))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr using (selected_gap_bounds hr ha).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr using (selected_gap_bounds hr ha).2

theorem gap_limit_index {R : ℝ} (hr : 0<R) :
    Tendsto (fun a => pairTime (a+2) R-pairTime a R) atTop (𝓝 (2*π)) := by
  have C : Continuous E := secondIntegral_joint_continuous.comp (continuous_id.prodMk continuous_const)
  have E0 : E 0=π/2 := by simp [E, secondIntegral, speed]
  have L (b : ℝ → ℝ) (B : Tendsto b atTop atTop) :
      Tendsto (fun a => 4*E (modulus (R/(2*b a)))) atTop (𝓝 (2*π)) := by
    have den := B.const_mul_atTop (by norm_num : (0:ℝ)<2)
    have h : Tendsto (fun a => R/(2*b a)) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨tendsto_const_nhds.div_atTop den, (den.eventually_gt_atTop 0).mono (fun a h => div_pos hr h)⟩
    have M := (tendsto_const_nhds (x := (4:ℝ))).mul (C.continuousAt.tendsto.comp (modulus_at_origin.comp h))
    rw [E0,show 4*(π/2)=2*π by ring] at M
    exact M
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (L id tendsto_id) (L (fun a => a+2) (tendsto_atTop_add_const_right _ _ tendsto_id))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha using (selected_gap_bounds hr ha).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha using (selected_gap_bounds hr ha).2

end JacobiConcrete.HalfTurn
