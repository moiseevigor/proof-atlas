import SE2Conjugate.ZeroHeadingFoldCoordinates
import SE2Conjugate.MovingScalarMinimum

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter Scalar
open scoped Topology ContDiff

abbrev FoldParameter := ℝ×ℝ

/-- Solve for the actual reduced amplitude and orient the horizontal
coordinate by the source sign. At the base parameters its vertical fiber
has the previously computed strictly positive second derivative. -/
theorem reduced_critical_curvature {k η σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (hs : σ≠0) (hz : cos η=0) (ha : sin (criticalAmplitude n k)≠0) :
    let A := criticalAmplitude n k
    let V := (reducedHorizontal n σ η ((k,A),0)).2
    let p : FoldParameter := (V,0)
    ∃ (a F : FoldParameter×ℝ → ℝ), a (p,k)=A ∧ ContDiffAt ℝ ∞ a (p,k) ∧
      ContDiffAt ℝ ∞ F (p,k) ∧
      (∀ᶠ z in 𝓝 (p,k), reducedHorizontal n σ η ((z.2,a z),z.1.2)=(σ*F z,z.1.1)) ∧
      fiberDerivative F (p,k)=0 ∧ 0<fiberDerivative (fiberDerivative F) (p,k) := by
  intro A V p
  let t : HeadingData := ((k,V),0)
  obtain ⟨b,bc,sb,sU,hit,_⟩ := fold_vertical_coordinates hk hn hs hz ha
  change b t=A at bc
  let rearrange := fun z : FoldParameter×ℝ => ((z.2,z.1.1),z.1.2)
  let a := fun z => b (rearrange z)
  let F := fun z : FoldParameter×ℝ => (reducedHorizontal n σ η ((z.2,a z),z.1.2)).1/σ
  have sm : ContDiffAt ℝ ∞ rearrange (p,k) := by unfold rearrange;fun_prop
  have Sa : ContDiffAt ℝ ∞ a (p,k) := sb.comp (f:=rearrange) (g:=b) (p,k) sm
  have SF : ContDiffAt ℝ ∞ F (p,k) := (sU.comp (f:=rearrange)
    (g:=fun w : HeadingData => (reducedHorizontal n σ η ((w.1.1,b w),w.2)).1) _ sm).div_const σ
  have physical : ∀ᶠ z in 𝓝 (p,k), reducedHorizontal n σ η ((z.2,a z),z.1.2)=(σ*F z,z.1.1) := by
    filter_upwards [sm.continuousAt.tendsto.eventually hit] with z eq
    exact Prod.ext (mul_div_cancel₀ _ hs).symm eq
  let g := fun x => a (p,x)
  have path : ContDiffAt ℝ ∞ (fun x : ℝ => (p,x)) k := contDiffAt_const.prodMk contDiffAt_id
  have sg := Sa.comp (g:=a) k path
  have atZero (x : ℝ) : reducedHorizontal n σ η ((x,g x),0)=
      (σ*cellU n x (g x),-σ*(-1)^n*cellV n x (g x)*sin η) := (reduced_heading_slice hz n σ).1
  have same : (fun x => F (p,x)) = fun x => cellU n x (g x) := by
    funext x;change (reducedHorizontal n σ η ((x,g x),0)).1/σ=_
    rw [atZero];exact mul_div_cancel_left₀ _ hs
  have v0 : V= -σ*(-1)^n*criticalTarget n k*sin η := congrArg Prod.snd ((reduced_heading_slice (A:=A) (k:=k) hz n σ).1)
  have se : sin η ≠ 0 := by intro h;simpa [hz,h] using sin_sq_add_cos_sq η
  have level : ∀ᶠ x in 𝓝 k, cellV n x (g x)=criticalTarget n k := by
    filter_upwards [path.continuousAt.tendsto.eventually physical] with x eq
    have H := congrArg Prod.snd eq
    change (reducedHorizontal n σ η ((x,g x),0)).2=V at H
    rw [atZero,v0] at H
    exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero _ (by norm_num)))
      (mul_right_cancel₀ se H)
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨stat,curv,pos,_⟩ := critical_level_curvature hk one (a:=g) bc sg level
  refine ⟨a,F,bc,Sa,SF,physical,?_,?_⟩
  · change deriv (fun x => F (p,x)) k=0
    rwa [same]
  · change 0<deriv (deriv (fun x => F (p,x))) k
    rwa [same,curv.deriv]

/-- The noncentral critical modulus and its oriented critical level vary
smoothly with the two regular target coordinates. -/
theorem moving_critical_modulus {k η σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (hs : σ≠0) (hz : cos η=0) (ha : sin (criticalAmplitude n k)≠0) :
    let A := criticalAmplitude n k
    let V := (reducedHorizontal n σ η ((k,A),0)).2
    let p : FoldParameter := (V,0)
    ∃ (a F : FoldParameter×ℝ → ℝ) (c : FoldParameter → ℝ),
      a (p,k)=A ∧ c p=k ∧ ContDiffAt ℝ ∞ a (p,k) ∧ ContDiffAt ℝ ∞ F (p,k) ∧
      ContDiffAt ℝ ∞ c p ∧ ContDiffAt ℝ ∞ (fun q => F (q,c q)) p ∧
      (∀ᶠ z in 𝓝 (p,k), reducedHorizontal n σ η ((z.2,a z),z.1.2)=(σ*F z,z.1.1)) ∧
      (∀ᶠ q in 𝓝 p, fiberDerivative F (q,c q)=0) ∧
      (∀ᶠ z in 𝓝 (p,k), fiberDerivative F z=0 ↔ c z.1=z.2) ∧
      ∀ᶠ z in 𝓝 (p,k), 0<fiberDerivative (fiberDerivative F) z := by
  intro A V p
  obtain ⟨a,F,ac,sa,sm,physical,stat,pos⟩ := reduced_critical_curvature hk hn hs hz ha
  obtain ⟨c,cc,sc,critical,unique,posNear⟩ := moving_minimum sm stat pos
  change c p=k at cc
  have sm' : ContDiffAt ℝ ∞ F (p,c p) := cc ▸ sm
  exact ⟨a,F,c,ac,cc,sa,sm,sc,sm'.comp (g:=F) p (contDiffAt_id.prodMk sc),physical,critical,unique,posNear⟩

end SE2Inverse.ZeroHeading
