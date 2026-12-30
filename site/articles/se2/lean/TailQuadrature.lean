import SE2Conjugate.ShortIntegral
import Mathlib.Analysis.Calculus.FDeriv.Partial

noncomputable section
namespace JacobiConcrete.Seam
open Real Set Filter MeasureTheory
open scoped Topology

/-- Modulus derivative of the signed quadrature, including negative upper limits. -/
def shortModulusSlope (m s : ℝ) := ∫ u in (0:ℝ)..s, slopeDensity m u

theorem signed_short_modulus {m s : ℝ} (hs : s^2<1) (hm : s^2<m) :
    HasDerivAt (shortIntegral s) (shortModulusSlope m s) m := by
  rcases lt_trichotomy s 0 with h|rfl|h
  · have H := short_modulus_derivative (s := -s) (by linarith) (by nlinarith) (by simpa using hm)
    have eq : shortIntegral s = fun v => -shortIntegral (-s) v := by
      funext v; rw [short_odd,neg_neg]
    rw [eq]
    apply H.neg.congr_deriv
    unfold shortModulusSlope
    rw [←intervalIntegral.integral_symm]
    simpa [slopeDensity] using
      (intervalIntegral.integral_comp_neg (f:=slopeDensity m) (a:=(0:ℝ)) (b:=s)).symm
  · change HasDerivAt (fun m => ∫ x in (0:ℝ)..0, shortDensity m x) _ m
    simpa [shortModulusSlope] using (hasDerivAt_const (x:=m) (c:=(0:ℝ)))
  · exact short_modulus_derivative h (by nlinarith) hm

private theorem density_at {m s : ℝ} (hs : s^2<1) (hm : s^2<m) :
    ContinuousAt (fun p : ℝ×ℝ => shortDensity p.1 p.2) (m,s) := by
  unfold shortDensity
  exact ContinuousAt.div (by fun_prop) (by fun_prop)
    (mul_ne_zero (sqrt_pos.mpr (sub_pos.mpr hs)).ne' (sqrt_pos.mpr (sub_pos.mpr hm)).ne')

private theorem slope_at {m s : ℝ} (hs : s^2<1) (hm : s^2<m) :
    ContinuousAt (fun p : ℝ×ℝ => slopeDensity p.1 p.2) (m,s) := by
  unfold slopeDensity
  apply ContinuousAt.neg
  exact ContinuousAt.div (by fun_prop) (by fun_prop)
    (mul_ne_zero (mul_ne_zero (by norm_num) (sqrt_pos.mpr (sub_pos.mpr hs)).ne')
      (pow_ne_zero _ (sqrt_pos.mpr (sub_pos.mpr hm)).ne'))

private theorem segment_sq {s x : ℝ} (hx : x∈uIcc 0 s) : x^2≤s^2 := by
  have H := uIcc_subset_Icc (show (0:ℝ)∈Icc (-|s|) |s| by constructor <;> linarith [abs_nonneg s])
    (show s∈Icc (-|s|) |s| from ⟨neg_abs_le _,le_abs_self _⟩) hx
  simpa using sq_le_sq' H.1 H.2

theorem signed_short_endpoint {m s : ℝ} (hs : s^2<1) (hm : s^2<m) :
    HasDerivAt (fun v => shortIntegral v m) (shortDensity m s) s := by
  have atp {x : ℝ} (hx : x^2<1) (hy : x^2<m) : ContinuousAt (shortDensity m) x :=
    (density_at hx hy).comp (g:=fun p : ℝ×ℝ => shortDensity p.1 p.2)
      (f:=fun v : ℝ => (m,v)) (continuousAt_const.prodMk continuousAt_id)
  have hc : ContinuousOn (shortDensity m) (uIcc 0 s) := fun x hx =>
    (atp ((segment_sq hx).trans_lt hs) ((segment_sq hx).trans_lt hm)).continuousWithinAt
  have meas : Measurable (shortDensity m) := by unfold shortDensity; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
    meas.aestronglyMeasurable.stronglyMeasurableAtFilter (atp hs hm)

private theorem open_strip {m s : ℝ} (hs : s^2<1) (hm : s^2<m) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 (m,s), p.2^2<1 ∧ p.2^2<p.1 :=
  ((continuousAt_snd.pow 2).eventually_lt continuousAt_const hs).and
    ((continuousAt_snd.pow 2).eventually_lt continuousAt_fst hm)

/-- Localize both square roots away from zero, giving a globally continuous
modulus-derivative density which agrees along the entire integration segment. -/
theorem short_slope_continuous {m s : ℝ} (hs : s^2<1) (hm : s^2<m) :
    ContinuousAt (fun p : ℝ×ℝ => shortModulusSlope p.1 p.2) (m,s) := by
  let e := min (1-s^2) (m-s^2)/2
  have ep : 0<e := by dsimp [e]; exact half_pos (lt_min (by linarith) (by linarith))
  have A : e<1-s^2 := by dsimp [e]; linarith [min_le_left (1-s^2) (m-s^2)]
  have B : e<m-s^2 := by dsimp [e]; linarith [min_le_right (1-s^2) (m-s^2)]
  let F := fun (v x : ℝ) => -(x^2/(2*√(max e (1-x^2))*√(max e (v-x^2))^3))
  have cont : Continuous F.uncurry := by
    change Continuous (fun p : ℝ×ℝ => -(p.2^2/(2*√(max e (1-p.2^2))*√(max e (p.1-p.2^2))^3)))
    apply Continuous.neg
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro p
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sqrt_pos.mpr (ep.trans_le (le_max_left _ _))).ne')
      (pow_ne_zero _ (sqrt_pos.mpr (ep.trans_le (le_max_left _ _))).ne')
  have H := (intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ:=volume) (a₀:=(0:ℝ)) cont).continuousAt (x:=(m,s))
  apply H.congr
  have a : ∀ᶠ p : ℝ×ℝ in 𝓝 (m,s), e<1-p.2^2 :=
    continuousAt_const.eventually_lt (continuousAt_const.sub (continuousAt_snd.pow 2)) A
  have b : ∀ᶠ p : ℝ×ℝ in 𝓝 (m,s), e<p.1-p.2^2 :=
    continuousAt_const.eventually_lt (continuousAt_fst.sub (continuousAt_snd.pow 2)) B
  filter_upwards [a,b] with p ha hb
  apply intervalIntegral.integral_congr
  intro x hx
  have sq := segment_sq hx
  simp [F,slopeDensity,max_eq_right (by linarith : e≤1-x^2),max_eq_right (by linarith : e≤p.1-x^2)]

theorem short_joint_derivative {m s : ℝ} (hs : s^2<1) (hm : s^2<m) :
    HasStrictFDerivAt (fun p : ℝ×ℝ => shortIntegral p.2 p.1)
      (integralDifferential (shortModulusSlope m s) (shortDensity m s)) (m,s) := by
  unfold integralDifferential
  apply hasStrictFDerivAt_uncurry_coprod (f:=fun m s => shortIntegral s m) (u:=(m,s))
    (f₁:=fun v x => (1 : ℝ →L[ℝ] ℝ).smulRight (shortModulusSlope v x))
    (f₂:=fun v x => (1 : ℝ →L[ℝ] ℝ).smulRight (shortDensity v x))
  · filter_upwards [open_strip hs hm] with p hp
    exact (signed_short_modulus hp.1 hp.2).hasFDerivAt
  · filter_upwards [open_strip hs hm] with p hp
    exact (signed_short_endpoint hp.1 hp.2).hasFDerivAt
  · exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.continuousAt.comp
      (short_slope_continuous hs hm)
  · exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.continuousAt.comp
      (density_at hs hm)
/-- A common bound for the signed primitive and both partial derivatives on the
closed tail strip, including its whole unit-modulus face. -/
theorem short_uniform_strip {S mc : ℝ} (hS : 0≤S) (hm : S^2<mc) (hc : mc≤1) :
    ∃ C : ℝ, 0≤C ∧ ∀ m∈Icc mc 1, ∀ s∈Icc (-S) S,
      |shortIntegral s m|≤C ∧ |shortDensity m s|≤C ∧ |shortModulusSlope m s|≤C := by
  let K := Icc mc 1 ×ˢ Icc (-S) S
  let F := fun p : ℝ×ℝ => |shortIntegral p.2 p.1|+|shortDensity p.1 p.2|+|shortModulusSlope p.1 p.2|
  have H : ContinuousOn F K := by
    intro p hp
    have Hs := sq_le_sq' hp.2.1 hp.2.2
    have A : p.2^2<1 := Hs.trans_lt (hm.trans_le hc)
    have B : p.2^2<p.1 := Hs.trans_lt (hm.trans_le hp.1.1)
    exact (((short_joint_derivative A B).continuousAt.abs.add (density_at A B).abs).add
      (short_slope_continuous A B).abs).continuousWithinAt
  have Kc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have ne : K.Nonempty := ⟨(mc,0),⟨⟨le_rfl,hc⟩,⟨by linarith,hS⟩⟩⟩
  obtain ⟨p,hp,top⟩ := Kc.exists_isMaxOn ne H
  refine ⟨F p,by dsimp [F]; positivity,?_⟩
  intro m h₁ s h₂
  have b := top (show (m,s)∈K from ⟨h₁,h₂⟩)
  change |shortIntegral s m|+|shortDensity m s|+|shortModulusSlope m s|≤F p at b
  constructor
  · linarith [abs_nonneg (shortDensity m s),abs_nonneg (shortModulusSlope m s)]
  constructor
  · linarith [abs_nonneg (shortIntegral s m),abs_nonneg (shortModulusSlope m s)]
  · linarith [abs_nonneg (shortIntegral s m),abs_nonneg (shortDensity m s)]
end JacobiConcrete.Seam
