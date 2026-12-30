import SE2Conjugate.ZeroHeadingBranches
import SE2Conjugate.SeamUpper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter Topology

def complementaryAngle (left : Bool) (u v k : ℝ) :=
  let h := sqrt (1-k^2)
  let a := arcsin (v*h/(k*sqrt (u^2+h^2)))
  let φ := arctan (u/h)
  if left then a-φ else π-a-φ

def complementaryIndex (left : Bool) (u v k : ℝ) :=
  let A := complementaryAngle left u v k
  (u*speed k A/sqrt (1-k^2)-firstIntegral k A+secondIntegral k A)/(2*(K k-Floquet.E k))

private theorem sine_angle_bound {x : ℝ} (lo : 0≤x) (hi : x≤π/2) :
    x ≤ π/2*sin x := by
  have H := mul_le_sin lo hi
  field_simp [pi_pos.ne'] at H
  linarith

theorem complementary_angle_error {u v k : ℝ} (hu : 0<u) (hv : 0<v) (hk : 1/2≤k) (hk1 : k<1)
    (left : Bool) :
    |complementaryAngle left u v k-(if left then -(π/2) else π/2)| ≤
      (π/2*((2*v+1)/u))*sqrt (1-k^2) := by
  let h := sqrt (1-k^2)
  have hh : 0<h := sqrt_pos.mpr (by nlinarith)
  let r := sqrt (u^2+h^2)
  have hr : u≤r := by
    calc u = sqrt (u^2) := (sqrt_sq hu.le).symm
         _ ≤ r := sqrt_le_sqrt (by nlinarith [sq_nonneg h])
  let x := v*h/(k*r)
  have hx : 0≤x := (div_pos (mul_pos hv hh) (mul_pos (by linarith) (hu.trans_le hr))).le
  have xbound : x≤2*v*h/u := by
    apply (div_le_div_iff₀ (mul_pos (by linarith : 0<k) (hu.trans_le hr)) hu).mpr
    have H : u ≤ 2*(k*r) := by nlinarith [mul_nonneg (show 0≤k-1/2 by linarith) (hu.trans_le hr).le]
    nlinarith [mul_nonneg (mul_pos hv hh).le (sub_nonneg.mpr H)]
  have sa : sin (arcsin x) ≤ x := by
    by_cases H : x≤1
    · exact (sin_arcsin (by linarith) H).le
    · exact (sin_le_one _).trans (le_of_not_ge H)
  have aa := (sine_angle_bound (arcsin_nonneg.mpr hx) (arcsin_le_pi_div_two x)).trans
    (mul_le_mul_of_nonneg_left (sa.trans xbound) pi_div_two_pos.le)
  let b := arctan (h/u)
  have hb : 0≤b := arctan_nonneg.mpr (div_nonneg hh.le hu.le)
  have sb : sin b ≤ h/u := by
    rw [show sin b = _ from sin_arctan (h/u)]
    apply div_le_self (div_nonneg hh.le hu.le)
    exact (one_le_sqrt.mpr (by nlinarith [sq_nonneg (h/u)]))
  have bb := (sine_angle_bound hb (arctan_lt_pi_div_two _).le).trans (mul_le_mul_of_nonneg_left sb pi_div_two_pos.le)
  have phi : arctan (u/h)=π/2-b := by simpa only [inv_div] using arctan_inv_of_pos (div_pos hh hu)
  have c : π/2*(2*v*h/u)+π/2*(h/u)=(π/2*((2*v+1)/u))*h := by ring
  change _ ≤ (π/2*((2*v+1)/u))*h
  rw [←c]
  cases left
  · change |π-arcsin x-arctan (u/h)-π/2| ≤ _
    rw [phi]; apply abs_le.mpr; constructor <;> linarith [arcsin_nonneg.mpr hx]
  · change |arcsin x-arctan (u/h)- -(π/2)| ≤ _
    rw [phi]; apply abs_le.mpr; constructor <;> linarith [arcsin_nonneg.mpr hx]

theorem incomplete_drift_error {k : ℝ} (hk : 0<k) (hk1 : k<1) (A B : ℝ) :
    |(firstIntegral k A-secondIntegral k A)-(firstIntegral k B-secondIntegral k B)| ≤
      (1/sqrt (1-k^2))*|A-B| := by
  let f := fun t => firstIntegral k t-secondIntegral k t
  have H (t : ℝ) := (hasDerivAt_firstIntegral k hk hk1 t).sub (hasDerivAt_secondIntegral k t)
  have bound (t : ℝ) : ‖deriv f t‖ ≤ 1/sqrt (1-k^2) := by
    rw [show deriv f t=_ from (H t).deriv,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ((speed_le_one k t).trans (one_le_weight k hk hk1 t)))]
    have low : sqrt (1-k^2) ≤ speed k t := sqrt_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr (sin_sq_le_one t))])
    exact (sub_le_self _ (speed_pos k hk hk1 t).le).trans (one_div_le_one_div_of_le (sqrt_pos.mpr (by nlinarith)) low)
  exact (convex_univ.norm_image_sub_le_of_norm_deriv_le (f:=f) (fun t _ => (H t).differentiableAt)
    (fun t _ => bound t) (mem_univ B) (mem_univ A))

private theorem quarter_drift (k : ℝ) (left : Bool) :
    let B := if left then -(π/2) else π/2
    firstIntegral k B-secondIntegral k B =
      (if left then -(1:ℝ) else 1)*(K k-Floquet.E k) := by
  intro B
  cases left
  · change _=1*_; rw [one_mul]; rfl
  · have negI (f : ℝ→ℝ) (even : ∀ x, f (-x)=f x) :
        (∫ x in (0:ℝ)..-(π/2), f x)= -(∫ x in (0:ℝ)..(π/2), f x) := by
      rw [←intervalIntegral.integral_symm]
      simpa [even] using (intervalIntegral.integral_comp_neg (f:=f) (a:=π/2) (b:=(0:ℝ))).symm
    change (∫ x in (0:ℝ)..-(π/2), weight k x)-(∫ x in (0:ℝ)..-(π/2), speed k x)=_
    rw [negI _ (by intro x;simp [weight,speed]), negI _ (by intro x;simp [speed])]
    change -K k-(-Floquet.E k) = -1*(K k-Floquet.E k)
    ring

/-- An explicit index error on the upper half of the modulus interval.
Both endpoint-layer contributions have uniform bounds before division by the drift. -/
theorem complementary_index_error {u v k : ℝ} (hu : 0<u) (hv : 0<v) (hk : 1/2≤k)
    (hk1 : k<1) (left : Bool) :
    let C := π/2*((2*v+1)/u)
    |complementaryIndex left u v k-(if left then (1:ℝ)/2 else -1/2)| ≤
      (u*(1+C)+C)/(2*(K k-Floquet.E k)) := by
  intro C
  have kp : 0<k := by linarith
  let h := sqrt (1-k^2)
  have hh : 0<h := sqrt_pos.mpr (by nlinarith)
  let A := complementaryAngle left u v k
  let B : ℝ := if left then -(π/2) else π/2
  have step : |A-B|≤C*h := complementary_angle_error hu hv hk hk1 left
  have cpos : 0<C := by dsimp [C]; positivity
  have cb : cos B=0 := by cases left <;> simp [B]
  have cosmall := abs_cos_sub_cos_le A B
  rw [cb,sub_zero] at cosmall
  have ds : (speed k A)^2 = h^2+(k*cos A)^2 := by
    change (sqrt (1-k^2*sin A^2))^2 = (sqrt (1-k^2))^2+_
    rw [sq_sqrt (radicand_pos k kp hk1 A).le,sq_sqrt (by nlinarith),mul_pow,cos_sq'];ring
  have small : |k*cos A|≤C*h := by
    rw [abs_mul,abs_of_pos kp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk1.le).trans (cosmall.trans step)
  have sp : speed k A≤(1+C)*h := by
    apply (sq_le_sq₀ (speed_pos k kp hk1 A).le (by positivity)).mp
    have H := (sq_le_sq₀ (abs_nonneg _) (mul_pos cpos hh).le).mpr small
    rw [sq_abs] at H
    rw [ds]; nlinarith [mul_nonneg cpos.le (sq_nonneg h)]
  have qbound : |u*speed k A/h|≤u*(1+C) := by
    rw [abs_of_pos (div_pos (mul_pos hu (speed_pos k kp hk1 A)) hh),div_le_iff₀ hh]
    nlinarith [mul_le_mul_of_nonneg_left sp hu.le]
  have dbound := (incomplete_drift_error kp hk1 A B).trans (mul_le_mul_of_nonneg_left step (one_div_pos.mpr hh).le)
  have cancel : 1/h*(C*h)=C := by field_simp
  rw [cancel,quarter_drift k left] at dbound
  let D := K k-Floquet.E k
  have dp : 0<D := sub_pos.mpr (by simpa only [full_K,full_E] using (full k kp hk1).E_lt_K)
  let s : ℝ := if left then -1 else 1
  have target : (if left then (1:ℝ)/2 else -1/2) = -(s/2) := by cases left <;> norm_num [s]
  have rewriteIndex : complementaryIndex left u v k - -(s/2) =
      (u*speed k A/h-((firstIntegral k A-secondIntegral k A)-s*D))/(2*D) := by
    change ((u*speed k A/h-firstIntegral k A+secondIntegral k A)/(2*D))- -(s/2) = _
    field_simp [dp.ne']; ring
  rw [target,rewriteIndex,abs_div,abs_of_pos (show 0<2*D by positivity)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add qbound dbound)) (by positivity : 0≤2*D)

theorem complementary_index_limit {u v : ℝ} (hu : 0<u) (hv : 0<v) (left : Bool) :
    Tendsto (complementaryIndex left u v) (𝓝[<] 1) (𝓝 (if left then (1:ℝ)/2 else -1/2)) := by
  let C := π/2*((2*v+1)/u)
  let M := u*(1+C)+C
  have sq : Tendsto (fun k : ℝ => k^2) (𝓝[<] 1) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [Pi.pow_def] using ((continuousAt_id (x := (1:ℝ))).pow 2).continuousWithinAt (s:=Iio 1) |>.tendsto
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk
      exact show k^2<1 by nlinarith [hk.1,hk.2]
  have drift := Seam.drift_upper_limit.comp sq
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ)/2<1 by norm_num),drift.eventually_gt_atTop (2*M/ε)] with k hk large
  have kp : 0<k := by linarith [hk.1]
  change 2*M/ε < 4*(K (√(k^2))-Floquet.E (√(k^2))) at large
  rw [sqrt_sq kp.le,div_lt_iff₀ he] at large
  have gap : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k kp hk.2).E_lt_K)
  rw [Real.dist_eq]
  apply (complementary_index_error hu hv hk.1.le hk.2 left).trans_lt
  apply (div_lt_iff₀ (by positivity)).mpr
  change M < _
  linarith

private theorem index_cont {u v k : ℝ} (hu : 0<u) (hk : k∈Ioo 0 1) (left : Bool) :
    ContinuousAt (complementaryIndex left u v) k := by
  have hh : 0<sqrt (1-k^2) := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have hr : 0<sqrt (u^2+sqrt (1-k^2)^2) := sqrt_pos.mpr (by positivity)
  have kp := hk.1.ne'
  have hn := hh.ne'
  have rn := hr.ne'
  have ac : ContinuousAt (complementaryAngle left u v) k := by
    cases left <;> unfold complementaryAngle <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop (disch := positivity)
  let A := complementaryAngle left u v
  have pair : ContinuousAt (fun x => (x,A x)) k := continuousAt_id.prodMk ac
  have incF := (firstIntegral_joint_continuousAt k (A k) hk.1 hk.2).comp (f:=fun x => (x,A x)) pair
  have incE := secondIntegral_joint_continuous.continuousAt.comp (f:=fun x => (x,A x)) pair
  have sp := speed_joint_continuous.continuousAt.comp (f:=fun x => (x,A x)) pair
  have dp : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)
  have complete := ((hasDerivAt_K k hk.1 hk.2).sub (hasDerivAt_completeSecond k hk.1 hk.2)).continuousAt
  apply ContinuousAt.div _ (continuousAt_const.mul complete) (mul_ne_zero (by norm_num) dp.ne')
  exact (((continuousAt_const.mul sp).div (by fun_prop) hn).sub incF).add incE

theorem complementary_index_bounded {u v : ℝ} (hu : 0<u) (hv : 0<v) (left : Bool) :
    let z := 1+u^2+v^2
    let t := 2*v^2/(z+sqrt (z^2-4*v^2))
    ∃ B : ℝ, ∀ k∈Ioo (0:ℝ) 1, t≤k^2 → |complementaryIndex left u v k| ≤ B := by
  intro z t
  have tp : 0<t := by dsimp [t,z]; positivity
  let target := if left then (1:ℝ)/2 else -1/2
  have near := (Metric.tendsto_nhds.mp (complementary_index_limit hu hv left)) 1 zero_lt_one
  obtain ⟨b,hb,tail⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp near
  obtain ⟨M,compact⟩ := (isCompact_Icc (a:=t) (b:=b)).exists_bound_of_continuousOn
    (f:=complementaryIndex left u v) (fun k hk => (index_cont hu ⟨tp.trans_le hk.1,hk.2.trans_lt hb⟩ left).continuousWithinAt)
  refine ⟨max M (1+|target|),?_⟩
  intro k hk lower
  by_cases cut : k≤b
  · exact (compact k ⟨by nlinarith [hk.1,hk.2],cut⟩).trans (le_max_left ..)
  · have H := tail (show k∈Ioo b 1 from ⟨lt_of_not_ge cut,hk.2⟩)
    change dist (complementaryIndex left u v k) target < 1 at H
    rw [Real.dist_eq] at H
    apply le_trans _ (le_max_right ..)
    calc |complementaryIndex left u v k| = |complementaryIndex left u v k-target+target| := by rw [sub_add_cancel]
         _ ≤ _ := (abs_add_le ..).trans (add_le_add H.le le_rfl)

end SE2Inverse.ZeroHeading
