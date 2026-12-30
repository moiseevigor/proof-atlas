import SE2Conjugate.SeamPhases

noncomputable section
open Real Set
namespace JacobiConcrete.Seam

def shortDensity (m x : ℝ) := x^2 / (√(1-x^2)*√(m-x^2))
def shortIntegral (s m : ℝ) := ∫ x in (0:ℝ)..s, shortDensity m x

private theorem density_continuous {m x : ℝ} (hx : x^2<1) (hm : x^2 < m) :
    ContinuousAt (shortDensity m) x := by
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  exact mul_ne_zero (sqrt_pos.mpr (by linarith)).ne' (sqrt_pos.mpr (by linarith)).ne'

private def primitive (k x : ℝ) :=
  firstIntegral k (arcsin (x/k)) - secondIntegral k (arcsin (x/k))

private theorem primitive_derivative {k x : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hx : |x|<k) :
    HasDerivAt (primitive k) (shortDensity (k^2) x) x := by
  have hp := hk.1
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have lo : -1 < x/k := (lt_div_iff₀ hp).2 (by linarith)
  have hi : x/k < 1 := (div_lt_iff₀ hp).2 (by linarith)
  have h := ((hasDerivAt_firstIntegral k hp hk.2 _).sub (hasDerivAt_secondIntegral k _)).comp x
    ((hasDerivAt_arcsin lo.ne' hi.ne).comp x ((hasDerivAt_id x).div_const k))
  apply h.congr_deriv
  have ha : 0<1-(x/k)^2 := by nlinarith [mul_pos (sub_pos.mpr hi) (by linarith : 0<1+x/k)]
  have he : k*(x/k)=x := by field_simp
  have sp : speed k (arcsin (x/k))=√(1-x^2) := by
    unfold speed; rw [sin_arcsin lo.le hi.le,← mul_pow,he]
  have hroot : √(k^2-x^2)=k*√(1-(x/k)^2) := by
    rw [show k^2-x^2=k^2*(1-(x/k)^2) by field_simp, sqrt_mul (sq_nonneg k),sqrt_sq hp.le]
  have hpos : 0<1-x^2 := by nlinarith [hk.2,mul_pos (sub_pos.mpr hu) (by linarith : 0<k+x)]
  unfold weight shortDensity
  simp only [Function.comp_apply,id_eq]
  rw [sp,hroot]
  field_simp [hp.ne',(sqrt_pos.mpr ha).ne',(sqrt_pos.mpr hpos).ne']
  rw [sq_sqrt hpos.le]
  ring

/-- The incomplete Jacobi difference equals the signed short integral. -/
theorem short_eq_difference {k s : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : |s|<k) :
    let J := core k hk.1 hk.2
    let u := quarterPhase s k
    shortIntegral s (k^2)=u-J.eps u := by
  intro J u
  have bound (x : ℝ) (hx : x∈uIcc 0 s) : |x|<k := by
    rw [mem_uIcc] at hx
    rcases hx with h|h <;> rw [abs_lt] <;> constructor <;> linarith [(abs_lt.mp hs).1,(abs_lt.mp hs).2,hk.1,h.1,h.2]
  have cont : ContinuousOn (shortDensity (k^2)) (uIcc 0 s) := by
    intro x hx
    obtain ⟨hl,hu⟩ := abs_lt.mp (bound x hx)
    have h : x^2 < k^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0<k+x)]
    exact (density_continuous (by nlinarith [hk.1,hk.2]) h).continuousWithinAt
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => primitive_derivative hk (bound x hx)) cont.intervalIntegrable
  change _ = firstIntegral k _ - secondIntegral k (amplitude k hk.1 hk.2 (firstIntegral k _))
  rw [amplitude_integral]
  simpa [shortIntegral,primitive,firstIntegral_zero,secondIntegral_zero] using H

/-- At fixed positive half-heading the quadrature is strictly decreasing in m. -/
theorem short_strictAnti {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    StrictAntiOn (shortIntegral s) (Ioi (s^2)) := by
  intro a ha b hb hab
  change s^2 < a at ha
  have bounds (x : ℝ) (hx : x∈Icc 0 s) : x^2 ≤ s^2 := by nlinarith [hx.1,hx.2,mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ s+x)]
  have hc (m : ℝ) (hm : s^2 < m) : ContinuousOn (shortDensity m) (Icc 0 s) := by
    intro x hx
    exact (density_continuous (by nlinarith [bounds x hx]) (lt_of_le_of_lt (bounds x hx) hm)).continuousWithinAt
  have lt (x : ℝ) (hx : x∈Icc 0 s) (hn : 0<x) : shortDensity b x<shortDensity a x := by
    have H := bounds x hx
    have ht : 0<√(1-x^2) := sqrt_pos.mpr (by nlinarith)
    have hA : 0<a-x^2 := by linarith
    apply div_lt_div_of_pos_left (sq_pos_of_pos hn) (mul_pos ht (sqrt_pos.mpr hA))
    exact mul_lt_mul_of_pos_left (sqrt_lt_sqrt hA.le (by linarith)) ht
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hs (hc b (ha.trans hab)) (hc a ha)
  · intro x hx
    exact (lt x ⟨hx.1.le,hx.2⟩ hx.1).le
  · exact ⟨s,⟨hs.le,le_rfl⟩,lt s ⟨hs.le,le_rfl⟩ hs⟩

theorem radii_via_integral {s k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : 0<s) (hsk : s<k) (n : ℕ) :
    let J := core k hk.1 hk.2
    let u := quarterPhase s k
    let v := 2*J.K-u
    J.radius 1 u (J.seamTime u n)=(n+1 : ℝ)*Floquet.length k-2*shortIntegral s (k^2) ∧
    J.radius 1 v (J.seamTime v n)=n*Floquet.length k+2*shortIntegral s (k^2) := by
  intro J u v
  have h := branch_radii hk hs hsk.le n
  have he := short_eq_difference hk (show |s|<k by rwa [abs_of_pos hs])
  have hd : J.driftLength=Floquet.length k := by
    change 4*(K k-(full k hk.1 hk.2).E)=_
    rw [full_E]; rfl
  rw [he,← hd]
  exact h

theorem long_increasing {s : ℝ} (hs : 0<s) (n : ℕ) :
    StrictMonoOn (fun k : ℝ => (n+1 : ℝ)*Floquet.length k-2*shortIntegral s (k^2)) (Ioo s 1) := by
  intro a ha b hb hab
  have hA : a∈Ioo (0:ℝ) 1 := ⟨hs.trans ha.1,ha.2⟩
  have hB : b∈Ioo (0:ℝ) 1 := ⟨hs.trans hb.1,hb.2⟩
  have hm : StrictMonoOn Floquet.length (Ioo (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun x hx => (Floquet.length_derivative hx).1.continuousAt.continuousWithinAt
    · exact fun x hx => (Floquet.length_derivative (interior_subset hx)).2
  have hq := short_strictAnti hs (ha.1.trans ha.2)
    (show a^2∈Ioi (s^2) from sq_lt_sq' (by linarith [ha.1]) ha.1)
    (show b^2∈Ioi (s^2) from sq_lt_sq' (by linarith [hb.1]) hb.1)
    (sq_lt_sq' (by linarith [hA.1]) hab)
  have hl := mul_lt_mul_of_pos_left (hm hA hB hab) (by positivity : 0<(n+1 : ℝ))
  dsimp; linarith

end JacobiConcrete.Seam

namespace JacobiConcrete.Seam
open MeasureTheory Filter
open scoped Topology

theorem short_odd (m s : ℝ) : shortIntegral (-s) m = -shortIntegral s m := by
  unfold shortIntegral
  rw [← intervalIntegral.integral_symm]
  simpa [shortDensity] using
    (intervalIntegral.integral_comp_neg (f := shortDensity m) (a := s) (b := (0:ℝ))).symm

def slopeDensity (m x : ℝ) := -(x^2 / (2*√(1-x^2)*√(m-x^2)^3))

private theorem density_derivative (m x : ℝ) (hx : x^2 < 1) (hm : x^2 < m) :
    HasDerivAt (fun m => shortDensity m x) (slopeDensity m x) m := by
  have ha := sqrt_pos.mpr (sub_pos.mpr hx)
  have hb := sqrt_pos.mpr (sub_pos.mpr hm)
  have h := (hasDerivAt_const m (x^2)).div
    ((((hasDerivAt_id' m).sub_const (x^2)).sqrt (sub_pos.mpr hm).ne').const_mul (√(1-x^2)))
    (mul_pos ha hb).ne'
  apply h.congr_deriv
  unfold slopeDensity
  field_simp [ha.ne',hb.ne']
  ring

/-- Differentiate the manuscript quadrature on its open modulus interval. -/
theorem short_modulus_derivative {s m : ℝ} (hs : 0<s) (hs1 : s<1) (hm : s^2 < m) :
    HasDerivAt (shortIntegral s) (∫ x in (0:ℝ)..s, slopeDensity m x) m := by
  let r := (s^2+m)/2
  have hr : s^2 < r := by dsimp [r]; linarith
  have hmr : r < m := by dsimp [r]; linarith
  have h1 : s^2 < 1 := by nlinarith
  have bound {x : ℝ} (hx : x∈Icc 0 s) : x^2 ≤ s^2 :=
    sq_le_sq' (by linarith [hx.1]) hx.2
  have meas (v : ℝ) : Measurable (shortDensity v) := by unfold shortDensity; fun_prop
  have meas' : Measurable (slopeDensity m) := by unfold slopeDensity; fun_prop
  have hc : ContinuousOn (shortDensity m) (Icc 0 s) := fun x hx =>
    (density_continuous ((bound hx).trans_lt h1) ((bound hx).trans_lt hm)).continuousWithinAt
  have hA := sqrt_pos.mpr (sub_pos.mpr h1)
  have hB := sqrt_pos.mpr (sub_pos.mpr hr)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := shortDensity) (F' := slopeDensity)
    (bound := fun _ => s^2/(2*√(1-s^2)*√(r-s^2)^3)) (Ioi_mem_nhds hmr)
    (Eventually.of_forall fun v => (meas v).aestronglyMeasurable) (hc.intervalIntegrable_of_Icc hs.le)
    meas'.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · apply Eventually.of_forall
    intro x hx v hv
    rw [uIoc_of_le hs.le] at hx
    have H := bound ⟨hx.1.le,hx.2⟩
    change r<v at hv
    rw [slopeDensity,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]
    apply div_le_div₀ (sq_nonneg _) H (by positivity)
    apply mul_le_mul (by gcongr) _ (by positivity) (by positivity)
    exact pow_le_pow_left₀ hB.le (sqrt_le_sqrt (by linarith)) 3
  · apply Eventually.of_forall
    intro x hx v hv
    rw [uIoc_of_le hs.le] at hx
    have H := bound ⟨hx.1.le,hx.2⟩
    exact density_derivative v x (H.trans_lt h1) (H.trans_lt (hr.trans hv))


theorem short_slope_negative {s m : ℝ} (hs : 0<s) (hs1 : s<1) (hm : s^2 < m) :
    deriv (shortIntegral s) m < 0 := by
  rw [(short_modulus_derivative hs hs1 hm).deriv]
  have pos (x : ℝ) (hx : x∈Icc 0 s) : 0<√(1-x^2) ∧ 0<√(m-x^2) := by
    have H : x^2 ≤ s^2 := sq_le_sq' (by linarith [hx.1]) hx.2
    exact ⟨sqrt_pos.mpr (by nlinarith),sqrt_pos.mpr (by linarith)⟩
  have hc : ContinuousOn (slopeDensity m) (Icc 0 s) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.neg
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact (mul_pos (mul_pos (by norm_num) (pos x hx).1) (pow_pos (pos x hx).2 3)).ne'
  have H := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hs hc
    (g := fun _ => (0:ℝ)) continuousOn_const (fun x _ => by apply neg_nonpos.mpr; positivity)
    ⟨s,⟨hs.le,le_rfl⟩,by
      obtain ⟨hA,hB⟩ := pos s ⟨hs.le,le_rfl⟩
      apply neg_lt_zero.mpr; positivity⟩
  simpa using H

end JacobiConcrete.Seam
