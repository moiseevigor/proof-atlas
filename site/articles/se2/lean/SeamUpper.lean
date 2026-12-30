import SE2Conjugate.SeamMinimum
import Mathlib.Analysis.SpecialFunctions.Artanh

noncomputable section
open Real Set Filter
open scoped Topology
namespace JacobiConcrete.Seam

theorem short_at_one {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    shortIntegral s 1=artanh s-s := by
  let F (x : ℝ) := (log (1+x)-log (1-x))/2-x
  have D (x : ℝ) (hx : x∈Icc 0 s) : HasDerivAt F (shortDensity 1 x) x := by
    have hp : 0<1+x := by linarith [hx.1]
    have hn : 0<1-x := by linarith [hx.2]
    have hd : 0<1-x^2 := by nlinarith [hx.1,hx.2]
    have A := ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id' x)).log hp.ne'
    have B := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).log hn.ne'
    apply (((A.sub B).div_const 2).sub (hasDerivAt_id' x)).congr_deriv
    unfold shortDensity; rw [← sq,sq_sqrt hd.le]
    simp only [Pi.sub_apply,Pi.add_apply]
    field_simp [hp.ne',hn.ne',hd.ne']; ring
  have C : ContinuousOn (shortDensity 1) (Icc 0 s) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    have h : 0<√(1-x^2) := sqrt_pos.mpr (by nlinarith [hx.1,hx.2])
    exact (mul_pos h h).ne'
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => D x (uIcc_of_le hs.le ▸ hx)) (C.intervalIntegrable_of_Icc hs.le)
  rw [artanh_eq_half_log ⟨by linarith,hs1.le⟩,log_div (by linarith : 1+s≠0) (by linarith : 1-s≠0)]
  simpa [shortIntegral,F,div_eq_mul_inv,mul_comm] using H

theorem short_upper_value {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    Tendsto (shortIntegral s) (𝓝[<] (1:ℝ)) (𝓝 (artanh s-s)) := by
  rw [← short_at_one hs hs1]
  exact (short_modulus_derivative hs hs1 (by nlinarith : s^2 < 1)).continuousAt.continuousWithinAt.tendsto

/-- Since E is at least one, the drift grows at least logarithmically. -/
theorem drift_upper_limit : Tendsto cellDrift (𝓝[<] (1:ℝ)) atTop := by
  let G (x : ℝ) := cellDrift x + 2*log (1-x)
  have D (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
      HasDerivAt G (2*Floquet.E (√x)/(1-x)+2*(-1/(1-x))) x := by
    have h := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).log (sub_pos.mpr hx.2).ne').const_mul 2
    apply ((drift_derivative hx).add h).congr_deriv
    simp [Pi.sub_apply]
  have mono : MonotoneOn G (Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun x hx => (D x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (D x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hm := interior_subset hx
      rw [(D x hm).deriv]
      have h := completeSecond_ge_one (show √x∈Ioo (0:ℝ) 1 from ⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩)
      change 1≤Floquet.E (√x) at h
      rw [← mul_div_assoc,← add_div]
      exact div_nonneg (by linarith) (sub_pos.mpr hm.2).le
  have hz : Tendsto (fun x : ℝ => 1-x) (𝓝[<] (1:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : ContinuousAt (fun x : ℝ => 1-x) 1 := by fun_prop
      simpa only [sub_self] using h.continuousWithinAt.tendsto (s := Iio 1)
    · filter_upwards [self_mem_nhdsWithin] with x hx using (show 0<1-x from sub_pos.mpr (show x<1 from hx))
  have L := tendsto_log_nhdsGT_zero.comp hz
  apply tendsto_atTop.mpr
  intro A
  filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ)<1 by norm_num),L.eventually_lt_atBot ((G (1/2)-A)/2)] with x hx hlog
  have h := mono (show (1/2:ℝ)∈Ioo 0 1 by constructor <;> norm_num) ⟨by linarith [hx.1],hx.2⟩ hx.1.le
  change log (1-x)<_ at hlog
  change G (1/2)≤cellDrift x+2*log (1-x) at h
  linarith

theorem shortRadius_upper_limit {s : ℝ} (hs : 0<s) (hs1 : s<1) {n : ℕ} (hn : 0<n) :
    Tendsto (shortRadius n s) (𝓝[<] (1:ℝ)) atTop :=
  (drift_upper_limit.const_mul_atTop (by exact_mod_cast hn : 0<(n:ℝ))).atTop_add
    ((short_upper_value hs hs1).const_mul 2)

theorem longRadius_upper_limit {s : ℝ} (hs : 0<s) (hs1 : s<1) (n : ℕ) :
    Tendsto (fun m => (n+1 : ℝ)*cellDrift m-2*shortIntegral s m) (𝓝[<] (1:ℝ)) atTop :=
  (drift_upper_limit.const_mul_atTop (by positivity : 0<(n+1 : ℝ))).atTop_add
    ((short_upper_value hs hs1).const_mul 2).neg

private theorem increasing_range {a b L : ℝ} {f : ℝ → ℝ} (hab : a<b)
    (mono : StrictMonoOn f (Ioo a b)) (hc : ContinuousOn f (Ioo a b))
    (hl : Tendsto f (𝓝[>] a) (𝓝 L)) (hr : Tendsto f (𝓝[<] b) atTop) :
    BijOn f (Ioo a b) (Ioi L) := by
  refine ⟨?_,mono.injOn,isPreconnected_Ioo.intermediate_value_Ioi
    (le_principal_iff.mpr (Ioo_mem_nhdsGT hab)) (le_principal_iff.mpr (Ioo_mem_nhdsLT hab)) hc hl hr⟩
  intro x hx
  obtain ⟨u,hu,hux⟩ := exists_between hx.1
  have U : u∈Ioo a b := ⟨hu,hux.trans hx.2⟩
  apply lt_of_le_of_lt _ (mono U hx hux)
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT hu] with y hy
  exact (mono ⟨hy.1,hy.2.trans U.2⟩ U hy.2).le

private theorem decreasing_range {a b H L : ℝ} {f : ℝ → ℝ} (hab : a<b)
    (mono : StrictAntiOn f (Ioo a b)) (hc : ContinuousOn f (Ioo a b))
    (hl : Tendsto f (𝓝[>] a) (𝓝 H)) (hr : Tendsto f (𝓝[<] b) (𝓝 L)) :
    BijOn f (Ioo a b) (Ioo L H) := by
  refine ⟨?_,mono.injOn,isPreconnected_Ioo.intermediate_value_Ioo
    (le_principal_iff.mpr (Ioo_mem_nhdsLT hab)) (le_principal_iff.mpr (Ioo_mem_nhdsGT hab)) hc hr hl⟩
  intro x hx
  obtain ⟨u,hu,hux⟩ := exists_between hx.1
  obtain ⟨v,hxv,hv⟩ := exists_between hx.2
  have U : u∈Ioo a b := ⟨hu,hux.trans hx.2⟩
  have V : v∈Ioo a b := ⟨hx.1.trans hxv,hv⟩
  constructor
  · apply lt_of_le_of_lt _ (mono hx V hxv)
    apply le_of_tendsto hr
    filter_upwards [Ioo_mem_nhdsLT hv] with y hy
    exact (mono V ⟨V.1.trans hy.1,hy.2⟩ hy.1).le
  · apply lt_of_lt_of_le (mono U hx hux)
    apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsGT hu] with y hy
    exact (mono ⟨hy.1,hy.2.trans U.2⟩ U hy.2).le

def longRadius (n : ℕ) (s m : ℝ) := (n+1 : ℝ)*cellDrift m-2*shortIntegral s m
def joinRadius (n : ℕ) (s : ℝ) := (n+1/2 : ℝ)*Floquet.length s

theorem long_range {s : ℝ} (hs : 0<s) (hs1 : s<1) (n : ℕ) :
    BijOn (longRadius n s) (Ioo (s^2) 1) (Ioi (joinRadius n s)) := by
  apply increasing_range (by nlinarith) _ _ (longRadius_lower_value hs hs1 n) (longRadius_upper_limit hs hs1 n)
  · intro a ha b hb hab
    have root {x : ℝ} (hx : x∈Ioo (s^2) 1) : √x∈Ioo s 1 :=
      ⟨by nlinarith [sq_sqrt ((sq_nonneg s).trans hx.1.le),hx.1,sqrt_nonneg x],
       by simpa using sqrt_lt_sqrt ((sq_nonneg s).trans hx.1.le) hx.2⟩
    have h := long_increasing hs n (root ha) (root hb) (sqrt_lt_sqrt ((sq_nonneg s).trans ha.1.le) hab)
    dsimp only [cellDrift]
    simpa only [sq_sqrt ((sq_nonneg s).trans ha.1.le),sq_sqrt ((sq_nonneg s).trans hb.1.le)] using h
  · intro x hx
    exact ((continuousAt_const.mul (drift_derivative ⟨(sq_nonneg s).trans_lt hx.1,hx.2⟩).continuousAt).sub
      (continuousAt_const.mul (short_modulus_derivative hs hs1 hx.1).continuousAt)).continuousWithinAt

theorem zero_short_range {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    BijOn (shortRadius 0 s) (Ioo (s^2) 1) (Ioo (2*(artanh s-s)) (joinRadius 0 s)) := by
  have E : shortRadius 0 s = fun x => 2*shortIntegral s x := by funext x; simp [shortRadius]
  rw [E]
  refine decreasing_range (by nlinarith) ?_ ?_ (E ▸ shortRadius_lower_value hs hs1 0) ?_
  · intro x hx y hy hxy
    simpa [shortRadius] using mul_lt_mul_of_pos_left (short_strictAnti hs hs1 hx.1 hy.1 hxy) (by norm_num : (0:ℝ)<2)
  · intro x hx
    exact (continuousAt_const.mul (short_modulus_derivative hs hs1 hx.1).continuousAt).continuousWithinAt
  · exact (short_upper_value hs hs1).const_mul 2

theorem positive_short_ranges {s : ℝ} (hs : 0<s) (hs1 : s<1) {n : ℕ} (hn : 0<n) :
    ∃ c∈Ioo (s^2) 1, IsMinOn (shortRadius n s) (Ioo (s^2) 1) c ∧
      BijOn (shortRadius n s) (Ioo (s^2) c) (Ioo (shortRadius n s c) (joinRadius n s)) ∧
      BijOn (shortRadius n s) (Ioo c 1) (Ioi (shortRadius n s c)) := by
  obtain ⟨c,hc,hz,down,up⟩ := minimum_branches hs hs1 hn
  have C {x : ℝ} (hx : x∈Ioo (s^2) 1) : ContinuousAt (shortRadius n s) x :=
    (continuousAt_const.mul (drift_derivative ⟨(sq_nonneg s).trans_lt hx.1,hx.2⟩).continuousAt).add
      (continuousAt_const.mul (short_modulus_derivative hs hs1 hx.1).continuousAt)
  obtain ⟨z,⟨hzm,hmin⟩,_⟩ := exists_unique_minimum hs hs1 hn
  have hcrit := (hmin.isLocalMin (Ioo_mem_nhds hzm.1 hzm.2)).deriv_eq_zero
  have eq := (radius_slope_increasing hs hs1 n).injOn hc hzm (hz.trans hcrit.symm)
  subst z
  exact ⟨c,hc,hmin,decreasing_range hc.1 (down.mono Ioo_subset_Ioc_self)
    (fun x hx => (C ⟨hx.1,hx.2.trans hc.2⟩).continuousWithinAt) (shortRadius_lower_value hs hs1 n)
    (C hc).continuousWithinAt.tendsto,increasing_range hc.2 (up.mono Ioo_subset_Ico_self)
    (fun x hx => (C ⟨hc.1.trans hx.1,hx.2⟩).continuousWithinAt) (C hc).continuousWithinAt.tendsto
    (shortRadius_upper_limit hs hs1 hn)⟩

private theorem drift_strict : StrictMonoOn cellDrift (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun x hx => (drift_derivative hx).continuousAt.continuousWithinAt
  · intro x hx'
    have hx := interior_subset hx'
    rw [(drift_derivative hx).deriv]
    have h := completeSecond_ge_one (show √x∈Ioo (0:ℝ) 1 from ⟨sqrt_pos.mpr hx.1,by simpa using sqrt_lt_sqrt hx.1.le hx.2⟩)
    exact div_pos (by change 0<2*Floquet.E (√x); linarith) (sub_pos.mpr hx.2)

private theorem drift_above_join {s c : ℝ} (hs : 0<s) (hs1 : s<1) (hc : c∈Ioo (s^2) 1) :
    Floquet.length s < cellDrift c := by
  have H := drift_strict (show s^2∈Ioo (0:ℝ) 1 from ⟨sq_pos_of_pos hs,by nlinarith⟩)
    (show c∈Ioo (0:ℝ) 1 from ⟨(sq_pos_of_pos hs).trans hc.1,hc.2⟩) hc.1
  simpa only [cellDrift,sqrt_sq hs.le] using H

theorem minimum_bounds {s c : ℝ} (hs : 0<s) (hs1 : s<1) {n : ℕ} (hn : 0<n)
    (hc : c∈Ioo (s^2) 1) (hmin : IsMinOn (shortRadius n s) (Ioo (s^2) 1) c) :
    n*Floquet.length s+2*(artanh s-s) < shortRadius n s c ∧
      shortRadius n s c < joinRadius n s := by
  refine ⟨?_,minimum_below_join hs hs1 hn hc hmin⟩
  have q := short_strictAnti hs hs1 (show c∈Ioi (s^2) from hc.1)
    (show (1:ℝ)∈Ioi (s^2) by change s^2 < 1; nlinarith) hc.2
  rw [short_at_one hs hs1] at q
  exact add_lt_add (mul_lt_mul_of_pos_left (drift_above_join hs hs1 hc) (by exact_mod_cast hn))
    (mul_lt_mul_of_pos_left q (by norm_num))

theorem consecutive_minimum_gap {s a b : ℝ} (hs : 0<s) (hs1 : s<1) (n : ℕ)
    (hmin : IsMinOn (shortRadius n s) (Ioo (s^2) 1) a) (hb : b∈Ioo (s^2) 1) :
    shortRadius n s a+Floquet.length s < shortRadius (n+1) s b := by
  have H := add_lt_add_of_le_of_lt (hmin hb) (drift_above_join hs hs1 hb)
  change shortRadius n s a+_ < _
  exact H.trans_eq (by simp [shortRadius]; ring)

theorem finite_cells {s R : ℝ} (hs : 0<s) (hs1 : s<1) :
    {n : ℕ | 0<n ∧ ∃ c∈Ioo (s^2) 1, IsMinOn (shortRadius n s) (Ioo (s^2) 1) c ∧
      shortRadius n s c ≤ R}.Finite := by
  apply (Set.finite_Iic ⌊(R-2*(artanh s-s))/Floquet.length s⌋₊).subset
  rintro n ⟨hn,c,hc,hmin,hr⟩
  have H := (minimum_bounds hs hs1 hn hc hmin).1.trans_le hr
  have L : 0<Floquet.length s := by
    unfold Floquet.length
    have h := (full s hs hs1).E_lt_K
    rw [full_E,full_K] at h
    exact mul_pos (by norm_num) (sub_pos.mpr h)
  apply Nat.le_floor
  apply (le_div_iff₀ L).mpr
  linarith
end JacobiConcrete.Seam
