import SE2Conjugate.SeamConvexity
import Mathlib.Analysis.Calculus.Darboux

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace JacobiConcrete.Seam

/-- Integrating just the last m−s² units gives an explicit divergent lower
bound on the magnitude of the negative quadrature derivative. -/
theorem short_slope_bound {s m : ℝ} (hs : 0<s) (hs1 : s<1) (hm : s^2 < m)
    (hnear : m-s^2<s/2) :
    deriv (shortIntegral s) m ≤ -(s^2/(64*√(m-s^2))) := by
  let d := m-s^2
  let h := √d
  let a := s-d
  have hd : 0<d := sub_pos.mpr hm
  have hh : 0<h := sqrt_pos.mpr hd
  have he : h^2=d := sq_sqrt hd.le
  have ha : 0≤a := by dsimp [a,d]; linarith
  have has : a ≤ s := by dsimp [a]; linarith
  have cont : ContinuousOn (slopeDensity m) (Icc 0 s) := by
    intro x hx
    have H : x^2 ≤ s^2 := sq_le_sq' (by linarith [hx.1]) hx.2
    have A : 0<√(1-x^2) := sqrt_pos.mpr (by nlinarith)
    have B : 0<√(m-x^2) := sqrt_pos.mpr (by linarith)
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.neg
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact (mul_pos (mul_pos (by norm_num) A) (pow_pos B 3)).ne'
  have I := (cont.mono (Icc_subset_Icc le_rfl has)).intervalIntegrable_of_Icc (μ := volume) ha
  have J := (cont.mono (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc (μ := volume) has
  have first : (∫ x in (0:ℝ)..a, slopeDensity m x) ≤ 0 := by
    simpa using intervalIntegral.integral_mono_on ha I (intervalIntegrable_const (b := a) (a := 0) (c := (0:ℝ)))
      (fun x _ => by apply neg_nonpos.mpr; positivity)
  have last : ∀ x∈Icc a s, slopeDensity m x ≤ -(s^2/(64*h^3)) := by
    intro x hx
    have hx0 := ha.trans hx.1
    have hx2 : x^2 ≤ s^2 := sq_le_sq' (by linarith) hx.2
    have A : 0<√(1-x^2) := sqrt_pos.mpr (by nlinarith)
    have B : 0<√(m-x^2) := sqrt_pos.mpr (by linarith)
    have A1 : √(1-x^2) ≤ 1 := by simpa using sqrt_le_sqrt (sub_le_self 1 (sq_nonneg x))
    have L : s-d≤x := hx.1
    have Bd : m-x^2 ≤ 4*d := by
      have hh1 := mul_nonneg (by linarith : 0≤d-(s-x)) (by linarith : 0 ≤ s+x)
      have hh2 := mul_nonneg hd.le (by linarith [hx.2] : 0≤2-(s+x))
      dsimp [d] at *; nlinarith
    have B2 : √(m-x^2) ≤ 2*h := by nlinarith [sq_sqrt (sqrt_pos.mp B).le]
    have hn : s^2/4 ≤ x^2 := by
      have H : s/2≤x := by dsimp [d] at L; linarith
      nlinarith [sq_le_sq' (by linarith : -x ≤ s/2) H]
    have hden : 2*√(1-x^2)*√(m-x^2)^3 ≤ 16*h^3 := by
      calc
        _ ≤ 2*1*(2*h)^3 := by gcongr
        _ = _ := by ring
    apply neg_le_neg
    calc
      s^2/(64*h^3) = (s^2/4)/(16*h^3) := by ring
      _ ≤ _ := div_le_div₀ (by positivity) hn (by positivity) hden
  have H := intervalIntegral.integral_mono_on has J
    (intervalIntegrable_const (c := -(s^2/(64*h^3)))) last
  rw [intervalIntegral.integral_const,smul_eq_mul] at H
  rw [(short_modulus_derivative hs hs1 hm).deriv,← intervalIntegral.integral_add_adjacent_intervals I J]
  change _ ≤ -(s^2/(64*h))
  have eq : (s-a)*(-(s^2/(64*h^3)))= -(s^2/(64*h)) := by
    rw [show s-a=h^2 by dsimp [a]; linarith]; field_simp [hh.ne']
  linarith

theorem short_slope_lower_limit {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    Tendsto (deriv (shortIntegral s)) (𝓝[>] (s^2)) atBot := by
  have H : Tendsto (fun m : ℝ => √(m-s^2)) (𝓝[>] (s^2)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : ContinuousAt (fun m : ℝ => √(m-s^2)) (s^2) := by fun_prop
      simpa using h.continuousWithinAt.tendsto (s := Ioi (s^2))
    · filter_upwards [self_mem_nhdsWithin] with x hx using sqrt_pos.mpr (sub_pos.mpr hx)
  have lim := (tendsto_inv_nhdsGT_zero.comp H).atTop_mul_neg
    (show -(s^2/64)<0 by nlinarith [sq_pos_of_pos hs]) tendsto_const_nhds
  apply tendsto_atBot_mono' _ ?_ lim
  filter_upwards [Ioo_mem_nhdsGT (show s^2<s^2+s/2 by linarith)] with x hx
  have h := short_slope_bound hs hs1 hx.1 (by linarith [hx.2] : x-s^2<s/2)
  simpa [Function.comp_def,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h

private theorem radius_diff {s m : ℝ} (hs : 0<s) (hs1 : s<1) (n : ℕ) (hm : m∈Ioo (s^2) 1) :
    HasDerivAt (shortRadius n s)
      (n*(2*Floquet.E (√m)/(1-m))+2*deriv (shortIntegral s) m) m :=
  ((drift_derivative ⟨(sq_nonneg s).trans_lt hm.1,hm.2⟩).const_mul (n:ℝ)).add
    ((short_modulus_derivative hs hs1 hm.1).differentiableAt.hasDerivAt.const_mul 2)

theorem slope_lower_limit {s : ℝ} (hs : 0<s) (hs1 : s<1) (n : ℕ) :
    Tendsto (deriv (shortRadius n s)) (𝓝[>] (s^2)) atBot := by
  have hc : ContinuousAt (fun m : ℝ => (n:ℝ)*(2*Floquet.E (√m)/(1-m))) (s^2) := by
    have H := (hasDerivAt_completeSecond s hs hs1).continuousAt
    rw [← sqrt_sq hs.le] at H
    have hE : ContinuousAt (fun m : ℝ => Floquet.E (√m)) (s^2) := H.comp continuous_sqrt.continuousAt
    apply continuousAt_const.mul
    exact (continuousAt_const.mul hE).div (by fun_prop) (by dsimp; nlinarith)
  have q := (short_slope_lower_limit hs hs1).const_mul_atBot (by norm_num : (0:ℝ)<2)
  have L := hc.continuousWithinAt.tendsto.add_atBot q
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show s^2 < 1 by nlinarith)] with x hx
  exact (radius_diff hs hs1 n hx).deriv.symm

/-- Each positive-index short branch attains its minimum at exactly one
interior squared modulus. -/
theorem exists_unique_minimum {s : ℝ} (hs : 0<s) (hs1 : s<1) {n : ℕ} (hn : 0<n) :
    ∃! c, c∈Ioo (s^2) 1 ∧ IsMinOn (shortRadius n s) (Ioo (s^2) 1) c := by
  have hdom : s^2 < 1 := by nlinarith
  obtain ⟨a,ha,ha'⟩ := (Filter.Eventually.and (p := fun m => m∈Ioo (s^2) 1) (Ioo_mem_nhdsGT hdom) ((slope_lower_limit hs hs1 n).eventually_lt_atBot 0)).exists
  obtain ⟨b,hb,hb'⟩ := (Filter.Eventually.and (p := fun m => m∈Ioo a 1) (Ioo_mem_nhdsLT ha.2) ((slope_upper_limit hs hs1 hn).eventually_gt_atTop 0)).exists
  have mem (x : ℝ) (hx : x∈Icc a b) : x∈Ioo (s^2) 1 := ⟨ha.1.trans_le hx.1,hx.2.trans_lt hb.2⟩
  obtain ⟨c,hc,hz⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hb.1.le
    (fun x hx => (radius_diff hs hs1 n (mem x hx)).differentiableAt.hasDerivAt.hasDerivWithinAt) ha' hb'
  have hc' := mem c (Ioo_subset_Icc_self hc)
  have hmin := (shortRadius_strictConvex hs hs1 n).convexOn.isMinOn_of_rightDeriv_eq_zero
    (show c∈interior (Ioo (s^2) 1) by rwa [isOpen_Ioo.interior_eq]) (by
      rw [((radius_diff hs hs1 n hc').differentiableAt.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ioi c))]
      exact hz)
  exact ⟨c,⟨hc',hmin⟩,fun y hy => minimum_unique hs hs1 n hy.1 hc' hy.2 hmin⟩

theorem minimum_branches {s : ℝ} (hs : 0<s) (hs1 : s<1) {n : ℕ} (hn : 0<n) :
    ∃ c∈Ioo (s^2) 1, deriv (shortRadius n s) c=0 ∧
      StrictAntiOn (shortRadius n s) (Ioc (s^2) c) ∧
      StrictMonoOn (shortRadius n s) (Ico c 1) := by
  obtain ⟨c,⟨hc,hmin⟩,_⟩ := exists_unique_minimum hs hs1 hn
  have hz := (hmin.isLocalMin (Ioo_mem_nhds hc.1 hc.2)).deriv_eq_zero
  refine ⟨c,hc,hz,?_,?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    · exact fun x hx => (radius_diff hs hs1 n ⟨hx.1,hx.2.trans_lt hc.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (radius_slope_increasing hs hs1 n ⟨hx.1,hx.2.trans hc.2⟩ hc hx.2).trans_eq hz
  · apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    · exact fun x hx => (radius_diff hs hs1 n ⟨hc.1.trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact hz ▸ radius_slope_increasing hs hs1 n hc ⟨hc.1.trans hx.1,hx.2⟩ hx.1

/-- Change back to the amplitude before taking the singular lower endpoint
of the signed integral. -/
theorem short_lower_value {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    Tendsto (shortIntegral s) (𝓝[>] (s^2)) (𝓝 (K s-Floquet.E s)) := by
  let A (m : ℝ) := arcsin (s/√m)
  have he : A (s^2)=π/2 := by simp [A,sqrt_sq hs.le,hs.ne']
  have hc : ContinuousAt (fun m : ℝ => (√m,A m)) (s^2) := by
    apply ContinuousAt.prodMk continuous_sqrt.continuousAt
    apply continuous_arcsin.continuousAt.comp
    exact continuousAt_const.div continuous_sqrt.continuousAt (by rw [sqrt_sq hs.le]; exact hs.ne')
  have hp : (√(s^2),A (s^2))=(s,π/2) := by rw [he,sqrt_sq hs.le]
  have F := firstIntegral_joint_continuousAt s (π/2) hs hs1
  rw [← hp] at F
  have H := ((F.sub secondIntegral_joint_continuous.continuousAt).comp (f := fun m : ℝ => (√m,A m)) hc).continuousWithinAt.tendsto (s := Ioi (s^2))
  change Tendsto _ _ (𝓝 (firstIntegral _ _-secondIntegral _ _)) at H
  change Tendsto _ _ (𝓝 (firstIntegral (√(s^2)) (A (s^2))-secondIntegral (√(s^2)) (A (s^2)))) at H
  rw [he,sqrt_sq hs.le] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (show s^2 < 1 by nlinarith)] with m hm
  have hm0 := (sq_nonneg s).trans_lt hm.1
  have hk : √m ∈ Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hm0,by simpa using sqrt_lt_sqrt hm0.le hm.2⟩
  have hsk : |s| < √m := by rw [abs_of_pos hs]; nlinarith [sq_sqrt hm0.le,hk.1,hm.1]
  have q := short_eq_difference hk hsk
  change shortIntegral s (√m^2) = firstIntegral _ _-secondIntegral _ (amplitude _ _ _ (firstIntegral _ _)) at q
  rw [sq_sqrt hm0.le,amplitude_integral] at q
  exact q.symm

private theorem drift_lower {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    Tendsto cellDrift (𝓝[>] (s^2)) (𝓝 (cellDrift (s^2))) := by
  have hc := (Floquet.length_derivative (show s∈Ioo (0:ℝ) 1 from ⟨hs,hs1⟩)).1.continuousAt
  have hh : ContinuousAt cellDrift (s^2) := by
    change ContinuousAt (fun m : ℝ => Floquet.length (√m)) (s^2)
    have h : ContinuousAt Floquet.length (√(s^2)) := by rwa [sqrt_sq hs.le]
    exact h.comp (f := Real.sqrt) continuous_sqrt.continuousAt
  exact hh.continuousWithinAt.tendsto

theorem shortRadius_lower_value {s : ℝ} (hs : 0<s) (hs1 : s<1) (n : ℕ) :
    Tendsto (shortRadius n s) (𝓝[>] (s^2)) (𝓝 ((n+1/2 : ℝ)*Floquet.length s)) := by
  have H := (drift_lower hs hs1).const_mul (n:ℝ)
  have T := H.add ((short_lower_value hs hs1).const_mul 2)
  change Tendsto _ _ (𝓝 ((n:ℝ)*cellDrift (s^2)+2*(K s-Floquet.E s))) at T
  rw [show (n+1/2 : ℝ)*Floquet.length s=n*cellDrift (s^2)+2*(K s-Floquet.E s) by unfold cellDrift Floquet.length; rw [sqrt_sq hs.le]; ring]
  exact T

theorem longRadius_lower_value {s : ℝ} (hs : 0<s) (hs1 : s<1) (n : ℕ) :
    Tendsto (fun m => (n+1 : ℝ)*cellDrift m-2*shortIntegral s m) (𝓝[>] (s^2))
      (𝓝 ((n+1/2 : ℝ)*Floquet.length s)) := by
  have H := ((drift_lower hs hs1).const_mul (n+1 : ℝ)).sub ((short_lower_value hs hs1).const_mul 2)
  rw [show (n+1/2 : ℝ)*Floquet.length s=(n+1 : ℝ)*cellDrift (s^2)-2*(K s-Floquet.E s) by
    unfold cellDrift Floquet.length; rw [sqrt_sq hs.le]; ring]
  exact H

theorem minimum_below_join {s c : ℝ} (hs : 0<s) (hs1 : s<1) {n : ℕ} (hn : 0<n)
    (hc : c∈Ioo (s^2) 1) (hmin : IsMinOn (shortRadius n s) (Ioo (s^2) 1) c) :
    shortRadius n s c < (n+1/2 : ℝ)*Floquet.length s := by
  obtain ⟨z,hz,hzero,down,up⟩ := minimum_branches hs hs1 hn
  have hcrit := (hmin.isLocalMin (Ioo_mem_nhds hc.1 hc.2)).deriv_eq_zero
  have eq := (radius_slope_increasing hs hs1 n).injOn hc hz (hcrit.trans hzero.symm)
  subst z
  obtain ⟨u,h1,h2⟩ := exists_between hc.1
  have hlt := down (show u∈Ioc (s^2) c from ⟨h1,h2.le⟩) ⟨hc.1,le_rfl⟩ h2
  apply hlt.trans_le
  apply ge_of_tendsto (shortRadius_lower_value hs hs1 n)
  filter_upwards [Ioo_mem_nhdsGT h1] with x hx
  exact (down ⟨hx.1,(hx.2.trans h2).le⟩ ⟨h1,h2.le⟩ hx.2).le

end JacobiConcrete.Seam
