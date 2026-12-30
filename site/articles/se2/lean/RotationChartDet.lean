import SE2Conjugate.RotationSpatialVariation
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.FinCases

noncomputable section
namespace SE2Inverse.PureOrientation
open Real Matrix Asymptotics Filter
open scoped Topology
open scoped Matrix

abbrev ChartPoint := Fin 3 → ℝ

/-- At initial heading zero, h₁=pₓ and h₃=−pᵧ in the manuscript conventions. -/
def pendulumMomentum (γ c : ℝ) : Momentum := (sin (γ/2),-c/2)

def rotationChartEndpoint (θ : Momentum → ℝ → ℝ) (q : ChartPoint) : ChartPoint :=
  let p := pendulumMomentum (q 0) (q 1)
  ![spatialProjection θ cos (q 2) p,spatialProjection θ sin (q 2) p,θ p (q 2)]

private def axis (j : Fin 3) : ChartPoint := Pi.single j 1

private theorem varying_gamma (γ : ℝ) :
    HasDerivAt (fun z => pendulumMomentum z 0) (cos (γ/2)/2,0) γ := by
  apply HasDerivAt.prodMk
  · simpa [pendulumMomentum,div_eq_mul_inv] using ((hasDerivAt_id' γ).div_const 2).sin
  · exact hasDerivAt_const _ _

private theorem varying_c (γ : ℝ) :
    HasDerivAt (pendulumMomentum γ) (0,-1/2) 0 := by
  apply HasDerivAt.prodMk
  · exact hasDerivAt_const _ _
  · simpa using (hasDerivAt_id' (0:ℝ)).neg.div_const 2

private theorem weighted_continuous (a f : ChartPoint → ℝ) (q : ChartPoint)
    (ha : DifferentiableAt ℝ a q) (az : a q=0) (hf : ContinuousAt f q) :
    DifferentiableAt ℝ (fun x => a x*f x) q := by
  have B := ha.isBigO_sub.norm_right
  have S : (fun x => f x-f q) =o[𝓝 q] (fun _ => (1:ℝ)) :=
    (isLittleO_one_iff _).mpr (by simpa using hf.tendsto.sub_const (f q))
  have small : HasFDerivAt (fun x => a x*(f x-f q)) (0 : ChartPoint →L[ℝ] ℝ) q := by
    rw [hasFDerivAt_iff_isLittleO]
    simp only [az,zero_mul,sub_zero,_root_.zero_apply]
    apply IsLittleO.of_norm_right
    simpa only [az,sub_zero,mul_one] using B.mul_isLittleO S
  have sum := small.differentiableAt.add (ha.mul_const (f q))
  apply sum.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro x
  change a x*f x=a x*(f x-f q)+a x*f q
  ring

/-- Continuity of the heading family already gives differentiability of both
spatial rows at a pure rotation, including the variable upper time limit. -/
theorem chart_spatial_differentiable (θ : Momentum → ℝ → ℝ) (hc : Continuous θ.uncurry)
    (g : ℝ → ℝ) (hg : Continuous g) (γ T : ℝ) (hγ : sin (γ/2)=0) :
    DifferentiableAt ℝ (fun q : ChartPoint =>
      spatialProjection θ g (q 2) (pendulumMomentum (q 0) (q 1))) ![γ,0,T] := by
  let p := fun q : ChartPoint => pendulumMomentum (q 0) (q 1)
  have cp : Continuous p := by dsimp [p,pendulumMomentum]; fun_prop
  have A (f : ℝ → ℝ) (hf : Continuous f) :
      Continuous (fun q : ChartPoint => headingMoment θ f g (q 2) (p q)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    · change Continuous (fun z : ChartPoint × ℝ => f (θ (p z.1) z.2)*g (θ (p z.1) z.2))
      have h := hc.comp ((cp.comp continuous_fst).prodMk continuous_snd)
      exact (hf.comp h).mul (hg.comp h)
    · exact continuous_apply 2
  have P : p ![γ,0,T] = 0 := by simp [p,pendulumMomentum,hγ]
  have term (f : ℝ → ℝ) (hf : Continuous f) (j : Momentum →L[ℝ] ℝ) :
      DifferentiableAt ℝ (fun q => j (p q)*headingMoment θ f g (q 2) (p q)) ![γ,0,T] := by
    apply weighted_continuous
    · apply j.differentiableAt.comp
      dsimp [p,pendulumMomentum]; fun_prop
    · rw [P,map_zero]
    · exact (A f hf).continuousAt
  have sum := (term cos continuous_cos (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (term sin continuous_sin (ContinuousLinearMap.snd ℝ ℝ ℝ))
  apply sum.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro q
  have H := hc.uncurry_left (p q)
  have I (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ) :
      IntervalIntegrable (fun t => c*(f (θ (p q) t)*g (θ (p q) t))) MeasureTheory.volume 0 (q 2) :=
    (continuous_const.mul ((hf.comp H).mul (hg.comp H))).intervalIntegrable _ _
  change spatialProjection θ g (q 2) (p q) = _
  unfold spatialProjection
  simp_rw [add_mul,mul_assoc]
  rw [intervalIntegral.integral_add (I cos continuous_cos _) (I sin continuous_sin _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rfl

/-- Determinant of the actual Fréchet derivative in (γ,c,T) coordinates,
for a differentiable endpoint family extending the base pure rotation. -/
theorem rotation_chart_determinant (θ : Momentum → ℝ → ℝ)
    (hc : Continuous θ.uncurry) (γ T : ℝ) (hγ : sin (γ/2)=0)
    (rotation : ∀ t, θ 0 t = -cos (γ/2)*t)
    (hd : DifferentiableAt ℝ (rotationChartEndpoint θ) ![γ,0,T]) :
    Matrix.det (fun i j : Fin 3 => fderiv ℝ (rotationChartEndpoint θ) ![γ,0,T] (axis j) i) = (T^2-sin T^2)/16 := by
  let D := fderiv ℝ (rotationChartEndpoint θ) ![γ,0,T]
  let X := fderiv ℝ (spatialProjection θ cos T) 0
  let Y := fderiv ℝ (spatialProjection θ sin T) 0
  let C := cos (γ/2)
  have ss : C^2=1 := by simpa [C,hγ] using sin_sq_add_cos_sq (γ/2)
  have P : pendulumMomentum γ 0 = 0 := by simp [pendulumMomentum,hγ]
  have g : HasDerivAt (fun z : ℝ => (![z,0,T] : ChartPoint)) (axis 0) γ := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    · exact hasDerivAt_id' _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  have c : HasDerivAt (fun z : ℝ => (![γ,z,T] : ChartPoint)) (axis 1) 0 := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' _
    · exact hasDerivAt_const _ _
  have t : HasDerivAt (fun z : ℝ => (![γ,0,z] : ChartPoint)) (axis 2) T := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' _
  have col (f : ℝ → ℝ) (hf : Continuous f) (i : Fin 3)
      (row : ∀ q : ChartPoint, rotationChartEndpoint θ q i =
        spatialProjection θ f (q 2) (pendulumMomentum (q 0) (q 1))) :
      D (axis 0) i = (C/2)*fderiv ℝ (spatialProjection θ f T) 0 (1,0) ∧
      D (axis 1) i = (-1/2)*fderiv ℝ (spatialProjection θ f T) 0 (0,1) ∧
      D (axis 2) i = 0 := by
    let L := fderiv ℝ (spatialProjection θ f T) 0
    have H : HasFDerivAt (spatialProjection θ f T) L (pendulumMomentum γ 0) := by
      rw [P]; exact (spatial_projection_derivative θ hc f hf T).differentiableAt.hasFDerivAt
    have R := (hasFDerivAt_apply i (rotationChartEndpoint θ ![γ,0,T])).comp _ hd.hasFDerivAt
    constructor
    · have actual : HasDerivAt (fun z => rotationChartEndpoint θ ![z,0,T] i) (D (axis 0) i) γ := by
        simpa only [Function.comp_def,D,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply] using R.comp_hasDerivAt γ g
      have model : HasDerivAt (fun z => spatialProjection θ f T (pendulumMomentum z 0)) (L (C/2,0)) γ := by
        simpa only [Function.comp_def] using H.comp_hasDerivAt γ (varying_gamma γ)
      have eq := actual.unique (model.congr_of_eventuallyEq (.of_forall fun z => row ![z,0,T]))
      rw [eq,show (C/2,(0:ℝ))=(C/2) • ((1,0):Momentum) by simp, map_smul]; rfl
    constructor
    · have actual : HasDerivAt (fun z => rotationChartEndpoint θ ![γ,z,T] i) (D (axis 1) i) 0 := by
        simpa only [Function.comp_def,D,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply] using R.comp_hasDerivAt 0 c
      have model : HasDerivAt (fun z => spatialProjection θ f T (pendulumMomentum γ z)) (L (0,-1/2)) 0 := by
        simpa only [Function.comp_def] using H.comp_hasDerivAt 0 (varying_c γ)
      have eq := actual.unique (model.congr_of_eventuallyEq (.of_forall fun z => row ![γ,z,T]))
      rw [eq,show ((0:ℝ),-1/2)=(-1/2:ℝ) • ((0,1):Momentum) by simp, map_smul]; rfl
    · apply (R.comp_hasDerivAt T t).unique
      apply (hasDerivAt_const T (0:ℝ)).congr_of_eventuallyEq
      apply Filter.Eventually.of_forall
      intro z
      change rotationChartEndpoint θ ![γ,0,z] i = 0
      rw [row]; change spatialProjection θ f z (pendulumMomentum γ 0)=0
      simp [P,spatialProjection]
  obtain ⟨xg,xc,xt⟩ := col cos continuous_cos 0 (fun _ => rfl)
  obtain ⟨yg,yc,yt⟩ := col sin continuous_sin 1 (fun _ => rfl)
  have ht : D (axis 2) 2 = -C := by
    have R := (hasFDerivAt_apply (2:Fin 3) (rotationChartEndpoint θ ![γ,0,T])).comp _ hd.hasFDerivAt
    apply (R.comp_hasDerivAt T t).unique
    apply (show HasDerivAt (fun z : ℝ => -C*z) (-C) T by simpa using (hasDerivAt_id' T).const_mul (-C)).congr_of_eventuallyEq
    exact .of_forall fun z => by change θ (pendulumMomentum γ 0) z = _; rw [P,rotation]
  have gram := spatial_momentum_determinant θ hc T (-C) (by simpa using ss) rotation
  change X (1,0)*Y (0,1)-X (0,1)*Y (1,0)=_ at gram
  change Matrix.det (fun i j : Fin 3 => D (axis j) i)=_
  erw [Matrix.det_fin_three]
  rw [xg,xc,xt,yg,yc,yt,ht]
  dsimp only [X,Y] at gram
  linear_combination C^2/4*gram + (T^2-sin T^2)/16*ss

/-- A second-order heading error in the momentum coordinates has zero
differential, also when the upper flight time varies. -/
theorem chart_heading_differentiable (θ : Momentum → ℝ → ℝ) (γ T σ : ℝ)
    (hγ : sin (γ/2)=0) (rotation : ∀ t, θ 0 t=σ*t)
    (bound : ∀ᶠ q : ChartPoint in 𝓝 ![γ,0,T],
      let p := pendulumMomentum (q 0) (q 1)
      |θ p (q 2)-σ*q 2| ≤ (|p.1|+|p.2|)^2*q 2) :
    DifferentiableAt ℝ (fun q : ChartPoint => θ (pendulumMomentum (q 0) (q 1)) (q 2)) ![γ,0,T] := by
  let z : ChartPoint := ![γ,0,T]
  let p := fun q : ChartPoint => pendulumMomentum (q 0) (q 1)
  let r := fun q : ChartPoint => |(p q).1|+|(p q).2|
  let err := fun q : ChartPoint => θ (p q) (q 2)-σ*q 2
  have P : p z=0 := by simp [z,p,pendulumMomentum,hγ]
  have dp : DifferentiableAt ℝ p z := by dsimp [p,pendulumMomentum]; fun_prop
  have rB : r =O[𝓝 z] (fun q => ‖q-z‖) := by
    have fst := dp.fst.isBigO_sub.norm_norm
    have snd := dp.snd.isBigO_sub.norm_norm
    simpa only [P,Prod.fst_zero,Prod.snd_zero,sub_zero,Real.norm_eq_abs] using fst.add snd
  have rc : ContinuousAt r z := dp.fst.continuousAt.abs.add dp.snd.continuousAt.abs
  have small : (fun q : ChartPoint => r q*q 2) =o[𝓝 z] (fun _ => (1:ℝ)) := by
    apply (isLittleO_one_iff _).mpr
    have H := (rc.mul (continuous_apply 2).continuousAt).tendsto
    simpa [r,P,Pi.mul_def] using H
  have E : err =O[𝓝 z] (fun q => r q*(r q*q 2)) := by
    apply IsBigO.of_bound'
    filter_upwards [bound] with q h
    change |err q| ≤ |r q*(r q*q 2)|
    exact (h.trans_eq (by dsimp only [r,p]; ring)).trans (le_abs_self _)
  have he : HasFDerivAt err (0 : ChartPoint →L[ℝ] ℝ) z := by
    rw [hasFDerivAt_iff_isLittleO]
    have ez : err z=0 := by simp [err,P,rotation]
    simp only [ez,sub_zero,_root_.zero_apply]
    apply IsLittleO.of_norm_right
    simpa only [mul_one] using E.trans_isLittleO (rB.mul_isLittleO small)
  have linear : DifferentiableAt ℝ (fun q : ChartPoint => σ*q 2) z := by fun_prop
  apply (he.differentiableAt.add linear).congr_of_eventuallyEq
  exact .of_forall fun q => by change _ = err q + σ*q 2; simp [err,p]

/-- The determinant follows from the local unit-energy heading equations.
No differentiability of the endpoint family is an input. -/
theorem unit_energy_chart_det (θ ω : Momentum → ℝ → ℝ) (hc : Continuous θ.uncurry)
    (γ T : ℝ) (hγ : sin (γ/2)=0) (ht : 0 < T)
    (rotation : ∀ t, θ 0 t = -cos (γ/2)*t)
    (family : ∀ᶠ q : ChartPoint in 𝓝 ![γ,0,T],
      let p := pendulumMomentum (q 0) (q 1)
      θ p 0=0 ∧ ∀ t ∈ Set.Icc 0 (q 2), HasDerivAt (θ p) (ω p t) t ∧
        0 ≤ -cos (γ/2)*ω p t ∧
        (ω p t)^2+(p.1*cos (θ p t)+p.2*sin (θ p t))^2=1) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
      fderiv ℝ (rotationChartEndpoint θ) ![γ,0,T] (Pi.single j 1) i
    A.det = (T^2-sin T^2)/16 ∧ 0 < A.det := by
  intro A
  have hs : (-cos (γ/2))^2=1 := by simpa [hγ] using sin_sq_add_cos_sq (γ/2)
  have time : ∀ᶠ q : ChartPoint in 𝓝 ![γ,0,T], 0 < q 2 :=
    (continuous_apply (A := fun _ : Fin 3 => ℝ) 2).continuousAt (Ioi_mem_nhds ht)
  have angular := chart_heading_differentiable θ γ T (-cos (γ/2)) hγ rotation (by
    filter_upwards [family,time] with q H hq
    let p := pendulumMomentum (q 0) (q 1)
    exact heading_quadratic_remainder p.1 p.2 _ (q 2) hs (θ p) (ω p) H.1
      (fun t hz => (H.2 t hz).1) (fun t hz => (H.2 t hz).2.1)
      (fun t hz => (H.2 t hz).2.2) _ (Set.right_mem_Icc.mpr hq.le))
  have det : A.det = _ := rotation_chart_determinant θ hc γ T hγ rotation (by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact chart_spatial_differentiable θ hc cos continuous_cos γ T hγ
    · exact chart_spatial_differentiable θ hc sin continuous_sin γ T hγ
    · exact angular)
  exact ⟨det,det.symm ▸ rotation_determinant_positive ht⟩

/-- Near zero spatial momentum the angular velocity never crosses zero.
The sign throughout the flight follows from the initial sign and energy. -/
theorem rotation_speed_sign (a b σ T : ℝ) (small : |a|+|b|<1)
    (θ ω : ℝ → ℝ) (cont : ContinuousOn ω (Set.Icc 0 T))
    (initial : 0 < σ*ω 0)
    (energy : ∀ t ∈ Set.Icc 0 T, (ω t)^2+(a*cos (θ t)+b*sin (θ t))^2=1) :
    ∀ t ∈ Set.Icc 0 T, 0 ≤ σ*ω t := by
  intro t ht
  by_contra! neg
  have sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht.2
  obtain ⟨z,hz,hzero⟩ := intermediate_value_Icc' ht.1
    (continuousOn_const.mul (cont.mono sub) : ContinuousOn (fun u => σ*ω u) (Set.Icc 0 t))
    (show (0:ℝ) ∈ Set.Icc (σ*ω t) (σ*ω 0) from ⟨neg.le,initial.le⟩)
  have σn : σ≠0 := by intro h; simp [h] at initial
  have wn : ω z=0 := (mul_eq_zero.mp hzero).resolve_left σn
  have E := energy z (sub hz)
  rw [wn] at E
  have bound : |a*cos (θ z)+b*sin (θ z)| < 1 := by
    refine lt_of_le_of_lt ((abs_add_le ..).trans (add_le_add ?_ ?_)) small
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  obtain ⟨lo,hi⟩ := abs_lt.mp bound
  nlinarith [mul_pos (sub_pos.mpr hi) (show 0<1+(a*cos (θ z)+b*sin (θ z)) by linarith)]

/-- The prescribed initial pendulum velocity and unit energy determine
the sign locally for all nearby chart points. -/
theorem hamiltonian_family_chart_det (θ ω : Momentum → ℝ → ℝ) (hc : Continuous θ.uncurry)
    (γ T : ℝ) (hγ : sin (γ/2)=0) (ht : 0<T)
    (rotation : ∀ t, θ 0 t = -cos (γ/2)*t)
    (family : ∀ᶠ q : ChartPoint in 𝓝 ![γ,0,T],
      let p := pendulumMomentum (q 0) (q 1)
      θ p 0=0 ∧ ω p 0 = -cos (q 0/2) ∧ ContinuousOn (ω p) (Set.Icc 0 (q 2)) ∧
        ∀ t ∈ Set.Icc 0 (q 2), HasDerivAt (θ p) (ω p t) t ∧
          (ω p t)^2+(p.1*cos (θ p t)+p.2*sin (θ p t))^2=1) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
      fderiv ℝ (rotationChartEndpoint θ) ![γ,0,T] (Pi.single j 1) i
    A.det = (T^2-sin T^2)/16 ∧ 0 < A.det := by
  apply unit_energy_chart_det θ ω hc γ T hγ ht rotation
  let z : ChartPoint := ![γ,0,T]
  let p := fun q : ChartPoint => pendulumMomentum (q 0) (q 1)
  have P : p z=0 := by simp [z,p,pendulumMomentum,hγ]
  have sp : ∀ᶠ q in 𝓝 z, |(p q).1|+|(p q).2|<1 := by
    have H : Continuous (fun q => |(p q).1|+|(p q).2|) := by dsimp [p,pendulumMomentum]; fun_prop
    exact H.continuousAt (Iio_mem_nhds (by simp [P]))
  have sg : ∀ᶠ q : ChartPoint in 𝓝 z, 0 < -cos (γ/2)*(-cos (q 0/2)) := by
    have H : Continuous (fun q : ChartPoint => -cos (γ/2)*(-cos (q 0/2))) := by fun_prop
    have sq : cos (γ/2)^2=1 := by simpa [hγ] using sin_sq_add_cos_sq (γ/2)
    apply H.continuousAt
    apply Ioi_mem_nhds
    change 0 < -cos (γ/2)*(-cos (γ/2))
    nlinarith
  filter_upwards [family,sp,sg] with q H hsmall hsign
  refine ⟨H.1,fun t hz => ⟨(H.2.2.2 t hz).1,?_,(H.2.2.2 t hz).2⟩⟩
  apply rotation_speed_sign (p q).1 (p q).2 (-cos (γ/2)) (q 2) hsmall (θ (p q)) (ω (p q)) H.2.2.1 _ (fun t hz => (H.2.2.2 t hz).2) t hz
  change 0 < -cos (γ/2)*ω (pendulumMomentum (q 0) (q 1)) 0
  rw [H.2.1]
  exact hsign

end SE2Inverse.PureOrientation
