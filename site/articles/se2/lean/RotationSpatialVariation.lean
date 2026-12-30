import SE2Conjugate.PureOrientation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace SE2Inverse.PureOrientation
open Real MeasureTheory Filter Asymptotics
open scoped Topology

abbrev Momentum := ℝ × ℝ
private abbrev px := ContinuousLinearMap.fst ℝ ℝ ℝ
private abbrev py := ContinuousLinearMap.snd ℝ ℝ ℝ

/-- At zero spatial momentum, continuity of the moving heading suffices:
the derivative of the angular coefficient is multiplied by zero. -/
theorem linear_times_continuous (L : Momentum →L[ℝ] ℝ) (f : Momentum → ℝ)
    (hf : ContinuousAt f 0) : HasFDerivAt (fun p => L p*f p) (f 0 • L) 0 := by
  have small : (fun p => f p-f 0) =o[𝓝 0] (fun _ => (1:ℝ)) :=
    (isLittleO_one_iff _).mpr (by simpa using hf.tendsto.sub_const (f 0))
  rw [hasFDerivAt_iff_isLittleO]
  simp only [map_zero,zero_mul,sub_zero,smul_apply,smul_eq_mul]
  have estimate := (L.isBigO_id (𝓝 0)).norm_right.mul_isLittleO small
  apply IsLittleO.of_norm_right
  simpa only [mul_one, mul_sub, mul_comm (L _) (f 0)] using estimate

def headingMoment (θ : Momentum → ℝ → ℝ) (f g : ℝ → ℝ) (T : ℝ) (p : Momentum) :=
  ∫ t in (0:ℝ)..T, f (θ p t)*g (θ p t)

def spatialProjection (θ : Momentum → ℝ → ℝ) (g : ℝ → ℝ) (T : ℝ) (p : Momentum) :=
  ∫ t in (0:ℝ)..T, (p.1*cos (θ p t)+p.2*sin (θ p t))*g (θ p t)

/-- The derivative of either Cartesian endpoint projection in the two
conserved momenta, for any jointly continuous family of headings. -/
theorem spatial_projection_derivative (θ : Momentum → ℝ → ℝ)
    (hθ : Continuous θ.uncurry) (g : ℝ → ℝ) (hg : Continuous g) (T : ℝ) :
    HasFDerivAt (spatialProjection θ g T)
      (headingMoment θ cos g T 0 • px + headingMoment θ sin g T 0 • py) 0 := by
  have cont (f : ℝ → ℝ) (hf : Continuous f) : Continuous (headingMoment θ f g T) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hf.comp hθ).mul (hg.comp hθ)) 0 T
  have split (p : Momentum) : spatialProjection θ g T p =
      px p*headingMoment θ cos g T p + py p*headingMoment θ sin g T p := by
    have H := hθ.uncurry_left p
    have I (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ) :
        IntervalIntegrable (fun t => c*(f (θ p t)*g (θ p t))) volume 0 T :=
      (continuous_const.mul ((hf.comp H).mul (hg.comp H))).intervalIntegrable _ _
    unfold spatialProjection headingMoment
    simp_rw [add_mul,mul_assoc]
    rw [intervalIntegral.integral_add (I cos continuous_cos _) (I sin continuous_sin _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    rfl
  exact ((linear_times_continuous px _ (cont cos continuous_cos).continuousAt).add
    (linear_times_continuous py _ (cont sin continuous_sin).continuousAt)).congr_of_eventuallyEq
      (.of_forall split)

/-- For either orientation the spatial derivative is a Gram matrix of
cosine and sine along the unperturbed rotation. Its determinant is independent
of the angular response of the perturbed family. -/
theorem spatial_momentum_determinant (θ : Momentum → ℝ → ℝ)
    (hc : Continuous θ.uncurry) (T σ : ℝ) (hs : σ^2=1)
    (rotation : ∀ t, θ 0 t=σ*t) :
    let X := fderiv ℝ (spatialProjection θ cos T) 0
    let Y := fderiv ℝ (spatialProjection θ sin T) 0
    X (1,0)*Y (0,1)-X (0,1)*Y (1,0) = (T^2-sin T^2)/4 := by
  intro X Y
  have C : ∀ t, cos (θ 0 t)=cos t := by
    intro t; rw [rotation]; rcases sq_eq_one_iff.mp hs with h|h <;> simp [h]
  have S : ∀ t, sin (θ 0 t)=σ*sin t := by
    intro t; rw [rotation]; rcases sq_eq_one_iff.mp hs with h|h <;> simp [h]
  have xx : headingMoment θ cos cos T 0=(cos T*sin T+T)/2 := by
    unfold headingMoment
    simp_rw [C,←sq]
    simp [integral_cos_sq]
  have xy : headingMoment θ sin cos T 0=σ*(sin T^2/2) := by
    unfold headingMoment
    simp_rw [C,S,mul_assoc]
    rw [intervalIntegral.integral_const_mul,integral_sin_mul_cos₁]; simp
  have yx : headingMoment θ cos sin T 0=σ*(sin T^2/2) := by
    rw [←xy]; unfold headingMoment; congr 1; funext t; ring
  have yy : headingMoment θ sin sin T 0=(T-sin T*cos T)/2 := by
    unfold headingMoment
    simp_rw [S,←sq,mul_pow,hs,one_mul]
    rw [integral_sin_sq]; simp; ring
  dsimp only [X,Y]
  rw [(spatial_projection_derivative θ hc cos continuous_cos T).fderiv,
      (spatial_projection_derivative θ hc sin continuous_sin T).fderiv,xx,xy,yx,yy]
  simp [px,py]
  linear_combination -(sin T)^2/4 * (sin_sq_add_cos_sq T) - (sin T)^4/4 * hs

/-- At positive time the spatial momentum columns are independent even
when the heading varies with the two momenta. -/
theorem spatial_momentum_regular (θ : Momentum → ℝ → ℝ) (hc : Continuous θ.uncurry)
    {T σ : ℝ} (ht : 0<T) (hs : σ^2=1) (rotation : ∀ t, θ 0 t=σ*t) :
    let X := fderiv ℝ (spatialProjection θ cos T) 0
    let Y := fderiv ℝ (spatialProjection θ sin T) 0
    0 < X (1,0)*Y (0,1)-X (0,1)*Y (1,0) := by
  dsimp only
  rw [spatial_momentum_determinant θ hc T σ hs rotation]
  exact div_pos (sub_pos.mpr (sin_sq_lt_sq ht.ne')) (by norm_num)

/-- On either fixed sign branch of the unit-energy surface, the angular
speed differs from the base rotation by at most the squared momentum bound. -/
theorem angular_speed_quadratic (a b θ ω σ : ℝ) (hs : σ^2=1)
    (branch : 0 ≤ σ*ω) (energy : ω^2+(a*cos θ+b*sin θ)^2=1) :
    |ω-σ| ≤ (|a|+|b|)^2 := by
  let u := a*cos θ+b*sin θ
  have E : ω^2+u^2=1 := energy
  have ub : |u| ≤ |a|+|b| := by
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have ub2 : u^2 ≤ (|a|+|b|)^2 := by
    calc
      u^2 = |u|^2 := (sq_abs u).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) ub 2
  apply le_trans _ ub2
  have bound : ω^2 ≤ 1 := by nlinarith [sq_nonneg u]
  rcases sq_eq_one_iff.mp hs with h|h
  · subst σ
    have nonneg : 0≤ω := by simpa using branch
    have top : ω≤1 := by nlinarith [sq_nonneg (ω-1)]
    rw [abs_of_nonpos (by linarith : ω-1≤0)]
    nlinarith [mul_nonneg nonneg (sub_nonneg.mpr top)]
  · subst σ
    have nonpos : ω≤0 := by simpa using branch
    have bottom : -1≤ω := by nlinarith [sq_nonneg (ω+1)]
    rw [abs_of_nonneg (by linarith : 0≤ω- -1)]
    nlinarith [mul_nonneg (neg_nonneg.mpr nonpos) (show 0≤1+ω by linarith)]

/-- Uniform in time on a bounded flight, the heading differs from the
reference rotation by second order in the spatial momenta. -/
theorem heading_quadratic_remainder (a b σ T : ℝ) (hs : σ^2=1)
    (θ ω : ℝ → ℝ) (initial : θ 0=0)
    (rate : ∀ t ∈ Set.Icc 0 T, HasDerivAt θ (ω t) t)
    (branch : ∀ t ∈ Set.Icc 0 T, 0 ≤ σ*ω t)
    (energy : ∀ t ∈ Set.Icc 0 T, (ω t)^2+(a*cos (θ t)+b*sin (θ t))^2=1) :
    ∀ t ∈ Set.Icc 0 T, |θ t-σ*t| ≤ (|a|+|b|)^2*t := by
  have H (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt (fun z => θ z-σ*z) (ω t-σ) t := by
    simpa only [Pi.sub_apply,Pi.sub_def,mul_one] using (rate t ht).sub ((hasDerivAt_id' t).const_mul σ)
  have bound (t : ℝ) (ht : t ∈ Set.Ico 0 T) : ‖ω t-σ‖ ≤ (|a|+|b|)^2 :=
    angular_speed_quadratic a b (θ t) (ω t) σ hs
      (branch t (Set.mem_Icc_of_Ico ht)) (energy t (Set.mem_Icc_of_Ico ht))
  intro t ht
  simpa only [initial,mul_zero,sub_zero,Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_le_segment' (fun z hz => (H z hz).hasDerivWithinAt)
      bound t ht

end SE2Inverse.PureOrientation
