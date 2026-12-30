import SE2Conjugate.CriticalPeakCoefficient
import SE2Conjugate.PeakHeightSign

noncomputable section
namespace JacobiConcrete.HalfTurn
open Filter Set Real SE2Inverse.ZeroHeading.Scalar
open scoped Topology ContDiff

theorem reflected_stationary_offset (U V w ν τ x : ℝ) :
    fiberDerivative (dilationResidual U V w ν (-1)) (τ,x)=
      fiberDerivative (dilationResidual U V w ν 1) (-τ,x) := by
  unfold fiberDerivative
  simp only [dilation_residual_reflection]

/-- At positive inverse scale the two heights have opposite signs in the
linear regime, and the same sign in the nondegenerate quadratic regime. -/
theorem critical_signed_height_chart {U V w ν : ℝ} (hu : 0<U) (hv : 0<V) (hw : 0<w)
    (hn : 0<ν) (sector : w*V<U) (hm : targetThreshold U V w∈Ioo (0:ℝ) 1)
    (root : 2*ν*completeGap (targetThreshold U V w)=sqrt (U^2+V^2)/sqrt (1+w^2)) :
    let t := sqrt (w*V/U)
    let H := dilationResidual U V w ν 1
    let N := dilationResidual U V w ν (-1)
    let L := deriv (fun τ => H (τ,t)) 0
    let A := 8*ν*deriv completeGap (targetThreshold U V w)*(U/sqrt (U^2+V^2))^2/(1+w^2)
    let b := deriv (fun τ => fiberDerivative H (τ,t)) 0
    let κ := deriv (deriv (fun τ => H (τ,t))) 0 / 2 + b^2/(4*A)
    ∃ c : ℝ → ℝ, c 0=t ∧ ContDiffAt ℝ ω c 0 ∧
      (∀ᶠ τ in 𝓝 0, fiberDerivative H (τ,c τ)=0 ∧ fiberDerivative N (τ,c (-τ))=0) ∧
      (L≠0 → ∀ᶠ τ in 𝓝[>] (0:ℝ), 0<L*H (τ,c τ) ∧ L*N (τ,c (-τ))<0) ∧
      (L=0 → κ≠0 → ∀ᶠ τ in 𝓝[>] (0:ℝ), 0<κ*H (τ,c τ) ∧ 0<κ*N (τ,c (-τ))) := by
  intro t H N L A b κ
  obtain ⟨c,base,sc,unique,_,second⟩ := critical_peak_coefficient hu hv hw hn sector 1 hm root
  let g := fun τ => H (τ,c τ)
  have sm : ContDiffAt ℝ ω H (0,c 0) := base ▸ critical_target_analytic hu hv hw sector 1 hm
  have pair : ContDiffAt ℝ ω (fun τ => (τ,c τ)) 0 := contDiffAt_id.prodMk sc
  have smooth : ContDiffAt ℝ 2 g 0 := (sm.comp 0 pair).of_le (by decide)
  have st : ∀ᶠ τ in 𝓝 (0:ℝ), fiberDerivative H (τ,c τ)=0 := by
    have approach : Tendsto (fun τ => (τ,c τ)) (𝓝 0) (𝓝 (0,t)) := by
      change Tendsto _ _ (𝓝 (0,sqrt (w*V/U)))
      rw [←base]
      exact pair.continuousAt.tendsto
    filter_upwards [approach.eventually unique] with τ eqn
    exact eqn.mpr rfl
  have reflect (τ : ℝ) : N (τ,c (-τ))=g (-τ) := dilation_residual_reflection _ _ _ _ _ _ _
  have dg : HasDerivAt g L 0 := by
    have deriv := critical_height_rate hu hv hw hn sector 1 hm root base (sc.differentiableAt (by decide))
    rw [base] at deriv
    exact deriv
  have zero : g 0=0 := by
    change H (0,c 0)=0
    rw [base]
    exact (critical_residual_maximum hu hv hw hn 1 hm root).1
  obtain ⟨linear,quadratic⟩ := height_sign_cases smooth zero dg second
  have negAt : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have negSide : Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨negAt.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0<τ)
    exact neg_ne_zero.mpr hτ.ne'
  refine ⟨c,base,sc,?_,?_,?_⟩
  · filter_upwards [st,negAt.eventually st] with τ h j
    exact ⟨h,(reflected_stationary_offset U V w ν τ _).trans j⟩
  · intro hnz
    filter_upwards [nhdsGT_le_nhdsNE 0 (linear hnz),negSide.eventually (linear hnz),self_mem_nhdsWithin]
      with τ h j (hτ : 0<τ)
    rw [reflect]
    change 0<L*g τ ∧ L*g (-τ)<0
    constructor
    · by_contra! hle
      linarith only [h,mul_nonpos_of_nonpos_of_nonneg hle hτ.le]
    · by_contra! hle
      linarith only [j,mul_nonneg hle hτ.le]
  · intro hl hk
    filter_upwards [nhdsGT_le_nhdsNE 0 (quadratic hl hk),negSide.eventually (quadratic hl hk)] with τ h j
    exact ⟨h,(reflect τ).symm ▸ j⟩

end JacobiConcrete.HalfTurn
