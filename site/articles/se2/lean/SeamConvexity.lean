import SE2Conjugate.ShortIntegral
import SE2Conjugate.CriticalModulus

noncomputable section
open Real Set
namespace JacobiConcrete.Seam

/-- The drift as a function of the manuscript's parameter m=k². -/
def cellDrift (m : ℝ) := Floquet.length (√m)

private theorem sqrt_admissible {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) : √m∈Ioo (0:ℝ) 1 :=
  ⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩

theorem drift_derivative {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    HasDerivAt cellDrift (2*Floquet.E (√m)/(1-m)) m := by
  have hk := sqrt_admissible hm
  apply ((Floquet.length_derivative hk).1.comp m (hasDerivAt_sqrt hm.1.ne')).congr_deriv
  rw [sq_sqrt hm.1.le]
  field_simp [hk.1.ne', (sub_pos.mpr hm.2).ne']
  ring

private theorem elliptic_bound {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    (1-k^2)*K k ≤ Floquet.E k := by
  unfold K firstIntegral Floquet.E secondIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by positivity)
    ((continuous_const.mul (weight_continuous k hk.1 hk.2)).intervalIntegrable _ _)
    ((speed_continuous k).intervalIntegrable _ _)
  intro x _
  unfold weight
  change (1-k^2)*(1/speed k x) ≤ speed k x
  rw [mul_one_div]
  apply (div_le_iff₀ (speed_pos k hk.1 hk.2 x)).2
  rw [← sq, speed_sq k x hk.1 hk.2]
  nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr (sin_sq_le_one x))]

private theorem drift_slope_k : StrictMonoOn (fun k : ℝ => Floquet.E k/(1-k^2)) (Ioo 0 1) := by
  have calcD (k : ℝ) (hk : k∈Ioo (0:ℝ) 1) :=
    (hasDerivAt_completeSecond k hk.1 hk.2).div
      ((hasDerivAt_const k (1:ℝ)).sub ((hasDerivAt_id' k).pow 2))
      (show (fun k : ℝ => 1-k^2) k≠0 by dsimp; nlinarith [hk.1,hk.2])
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun k hk => (calcD k hk).continuousAt.continuousWithinAt
  · intro k hki
    have hk := interior_subset hki
    have h := calcD k hk
    rw [show deriv (fun k : ℝ => Floquet.E k/(1-k^2)) k=_ from h.deriv]
    apply div_pos _ (sq_pos_of_pos (by dsimp; nlinarith [hk.1,hk.2]))
    dsimp
    have he : 0<Floquet.E k := by simpa only [full_E] using (full k hk.1 hk.2).E_pos
    have hbound := elliptic_bound hk
    change 0< (Floquet.E k-K k)/k*(1-k^2)-Floquet.E k*(0-2*k^(2-1)*1) 
    apply (mul_pos_iff_of_pos_right hk.1).mp
    simp only [Nat.reduceSub,pow_one,mul_one]
    rw [show ((Floquet.E k-K k)/k*(1-k^2)-Floquet.E k*(0-2*k))*k = (Floquet.E k-K k)*(1-k^2)+2*k^2*Floquet.E k by field_simp [hk.1.ne']; ring]
    nlinarith [mul_pos (sq_pos_of_pos hk.1) he]

theorem short_slope_increasing {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    StrictMonoOn (deriv (shortIntegral s)) (Ioi (s^2)) := by
  intro a ha b hb hab
  rw [(short_modulus_derivative hs hs1 ha).deriv,(short_modulus_derivative hs hs1 hb).deriv]
  have pos (m : ℝ) (hm : s^2 < m) (x : ℝ) (hx : x∈Icc 0 s) :
      0<√(1-x^2) ∧ 0<√(m-x^2) := by
    have H : x^2 ≤ s^2 := sq_le_sq' (by linarith [hx.1]) hx.2
    exact ⟨sqrt_pos.mpr (by nlinarith),sqrt_pos.mpr (by linarith)⟩
  have cont (m : ℝ) (hm : s^2 < m) : ContinuousOn (slopeDensity m) (Icc 0 s) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.neg
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact (mul_pos (mul_pos (by norm_num) (pos m hm x hx).1) (pow_pos (pos m hm x hx).2 3)).ne'
  have cmp (x : ℝ) (hx : x∈Icc 0 s) (hpos : 0<x) : slopeDensity a x < slopeDensity b x := by
    apply neg_lt_neg
    obtain ⟨h1,h2⟩ := pos a ha x hx
    apply div_lt_div_of_pos_left (sq_pos_of_pos hpos) (by positivity)
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply pow_lt_pow_left₀ _ h2.le (by decide)
    exact sqrt_lt_sqrt (sqrt_pos.mp h2).le (by linarith)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hs (cont a ha) (cont b hb)
    (fun x hx => (cmp x ⟨hx.1.le,hx.2⟩ hx.1).le) ⟨s,⟨hs.le,le_rfl⟩,cmp s ⟨hs.le,le_rfl⟩ hs⟩

def shortRadius (n : ℕ) (s m : ℝ) := n*cellDrift m+2*shortIntegral s m

private theorem in_domain {s x : ℝ} (hx : x∈Ioo (s^2) 1) : x∈Ioo (0:ℝ) 1 :=
  ⟨(sq_nonneg s).trans_lt hx.1,hx.2⟩

private theorem radius_derivative {s x : ℝ} (hs : 0<s) (hs1 : s<1) (n : ℕ) (hx : x∈Ioo (s^2) 1) :
    HasDerivAt (shortRadius n s) (n*(2*Floquet.E (√x)/(1-x))+2*deriv (shortIntegral s) x) x :=
  ((drift_derivative (in_domain hx)).const_mul (n:ℝ)).add
    ((short_modulus_derivative hs hs1 hx.1).differentiableAt.hasDerivAt.const_mul 2)

theorem radius_slope_increasing {s : ℝ} (hs : 0<s) (hs1 : s<1) (n : ℕ) :
    StrictMonoOn (deriv (shortRadius n s)) (Ioo (s^2) 1) := by
  intro a ha b hb hab
  have h := drift_slope_k (sqrt_admissible (in_domain ha)) (sqrt_admissible (in_domain hb)) (sqrt_lt_sqrt (in_domain ha).1.le hab)
  dsimp only at h
  rw [sq_sqrt (in_domain ha).1.le,sq_sqrt (in_domain hb).1.le] at h
  rw [(radius_derivative hs hs1 n ha).deriv,(radius_derivative hs hs1 n hb).deriv]
  have H := short_slope_increasing hs hs1 ha.1 hb.1 hab
  apply add_lt_add_of_le_of_lt
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    simpa only [mul_div_assoc] using (mul_le_mul_of_nonneg_left h.le (by norm_num : (0:ℝ)≤2))
  · linarith

theorem shortRadius_strictConvex {s : ℝ} (hs : 0<s) (hs1 : s<1) (n : ℕ) :
    StrictConvexOn ℝ (Ioo (s^2) 1) (shortRadius n s) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo _ _)
    (fun x hx => (radius_derivative hs hs1 n hx).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  exact radius_slope_increasing hs hs1 n

theorem no_three_roots {s a b c R : ℝ} (hs : 0<s) (hs1 : s<1) (n : ℕ)
    (ha : a∈Ioo (s^2) 1) (hc : c∈Ioo (s^2) 1) (hab : a<b) (hbc : b<c)
    (hA : shortRadius n s a=R) (hC : shortRadius n s c=R) : shortRadius n s b ≠ R := by
  intro hB
  have H := (shortRadius_strictConvex hs hs1 n).slope_strict_mono_adjacent ha hc hab hbc
  simp [hA,hB,hC] at H

theorem minimum_unique {s a b : ℝ} (hs : 0<s) (hs1 : s<1) (n : ℕ)
    (ha : a∈Ioo (s^2) 1) (hb : b∈Ioo (s^2) 1)
    (hA : IsMinOn (shortRadius n s) (Ioo (s^2) 1) a)
    (hB : IsMinOn (shortRadius n s) (Ioo (s^2) 1) b) : a=b :=
  (shortRadius_strictConvex hs hs1 n).eq_of_isMinOn hA hB ha hb

open Filter
open scoped Topology

theorem slope_upper_limit {s : ℝ} (hs : 0<s) (hs1 : s<1) {n : ℕ} (hn : 0<n) :
    Tendsto (deriv (shortRadius n s)) (𝓝[<] (1:ℝ)) atTop := by
  let c := (s^2+1)/2
  have hc : c∈Ioo (s^2) 1 := by constructor <;> dsimp [c] <;> nlinarith
  apply tendsto_atTop.mpr
  intro A
  let B := |A|+|2*deriv (shortIntegral s) c|+1
  have hp : 0<B := by dsimp [B]; positivity
  have hcut : 1-1/B < 1 := by linarith [one_div_pos.mpr hp]
  filter_upwards [Ioo_mem_nhdsLT hc.2,Ioo_mem_nhdsLT hcut] with m hcm hcutm
  have hm : m∈Ioo (s^2) 1 := ⟨hc.1.trans hcm.1,hcm.2⟩
  have hq := short_slope_increasing hs hs1 hc.1 hm.1 hcm.1
  have he := completeSecond_ge_one (sqrt_admissible (in_domain hm))
  change 1 ≤ Floquet.E (√m) at he
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : (1-m)*B < 1 := (lt_div_iff₀ hp).mp (by linarith [hcutm.1] : 1-m<1/B)
  have hdiv : B < 2*Floquet.E (√m)/(1-m) := (lt_div_iff₀ (sub_pos.mpr hm.2)).mpr (by nlinarith)
  have hmul := mul_le_mul_of_nonneg_right hN (hp.trans hdiv).le
  rw [(radius_derivative hs hs1 n hm).deriv]
  dsimp [B] at hdiv
  linarith [le_abs_self A, neg_abs_le (2*deriv (shortIntegral s) c)]

end JacobiConcrete.Seam
