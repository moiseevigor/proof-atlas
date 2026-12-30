import SE2Conjugate.PureOrientation
import SE2Conjugate.RotationFlow

open SE2Inverse.PureOrientation Real Set
namespace AtlasEndpoints

-- Retain the names of all premises to compare the signatures literally.
set_option linter.unusedVariables false

-- The first example checks the original signature. Then delete only 0 < T.
example : ∀ {T : ℝ} (hT : 0 < T) (a b : ℝ) (x y θ u : ℝ → ℝ)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (u t * cos (θ t)) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (u t * sin (θ t)) t)
    (hu : ∀ t ∈ Icc 0 T, u t = a*cos (θ t)+b*sin (θ t))
    (hθ : ContinuousOn θ (Icc 0 T)) (rx : x T=x 0) (ry : y T=y 0),
    ∀ t ∈ Icc 0 T, u t = 0 := @SE2Inverse.PureOrientation.return_control_zero

theorem noDuration : ¬ (∀ {T : ℝ} (a b : ℝ) (x y θ u : ℝ → ℝ)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (u t * cos (θ t)) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (u t * sin (θ t)) t)
    (hu : ∀ t ∈ Icc 0 T, u t = a*cos (θ t)+b*sin (θ t))
    (hθ : ContinuousOn θ (Icc 0 T)) (rx : x T=x 0) (ry : y T=y 0),
    ∀ t ∈ Icc 0 T, u t = 0) := by
  intro h
  have bad := @h 0 1 0 (fun t => t) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    (fun t _ => by simpa using hasDerivAt_id' t)
    (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ))
    (fun t _ => by simp) continuousOn_const rfl rfl 0 (by simp)
  exact one_ne_zero bad

#print axioms noDuration

-- Keep T positive and drop just x 0 = 0. Take zero momentum and x ≡ 1.
example : ∀ (σ : ℝ) (hs : σ^2=1) (p : Momentum) (hp : |p.1|+|p.2|<1/2)
    (θ ω x g : ℝ → ℝ) (hg : Continuous g) (T : ℝ) (initial : θ 0=0) (sign : 0<σ*ω 0)
    (cont : ContinuousOn ω (Icc 0 T))
    (rate : ∀ t ∈ Icc 0 T, HasDerivAt θ (ω t) t)
    (energy : ∀ t ∈ Icc 0 T, (ω t)^2+(translation p (θ t))^2=1)
    (origin : x 0=0)
    (velocity : ∀ t ∈ Icc 0 T, HasDerivAt x (translation p (θ t)*g (θ t)) t),
    ∀ t ∈ Icc 0 T, x t=spatialProjection (flowHeading σ) g t p := @SE2Inverse.PureOrientation.flow_spatial_unique

theorem noOrigin : ¬ (∀ (σ : ℝ) (hs : σ^2=1) (p : Momentum) (hp : |p.1|+|p.2|<1/2)
    (θ ω x g : ℝ → ℝ) (hg : Continuous g) (T : ℝ) (initial : θ 0=0) (sign : 0<σ*ω 0)
    (cont : ContinuousOn ω (Icc 0 T))
    (rate : ∀ t ∈ Icc 0 T, HasDerivAt θ (ω t) t)
    (energy : ∀ t ∈ Icc 0 T, (ω t)^2+(translation p (θ t))^2=1)
    (velocity : ∀ t ∈ Icc 0 T, HasDerivAt x (translation p (θ t)*g (θ t)) t),
    ∀ t ∈ Icc 0 T, x t=spatialProjection (flowHeading σ) g t p) := by
  intro h
  have bad := @h 1 (by norm_num) (0,0) (by norm_num)
    (fun t => t) (fun _ => 1) (fun _ => 1) (fun _ => 0) continuous_const 1
    rfl (by norm_num) continuousOn_const (fun t _ => hasDerivAt_id' t)
    (fun t _ => by simp [translation])
    (fun t _ => by simpa using hasDerivAt_const t (1 : ℝ)) 0 (by simp)
  exact one_ne_zero (bad.trans (flow_spatial_rate 1 (0,0) (fun _ => 0) continuous_const 0).1)

#print axioms noOrigin
end AtlasEndpoints
