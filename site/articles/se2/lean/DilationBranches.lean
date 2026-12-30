import SE2Conjugate.DilationConfinement
import SE2Conjugate.RealCellCurvature

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter
open scoped Topology ContDiff

def dilationSigma (U z x : ℝ) := x^2*(U^2+z^2)/(U^2*x^2+z^2)
def dilationMu (U z w x : ℝ) := (x^2+w^2)/((1+w^2)*dilationSigma U z x)
def dilationResidual (U V w ν ε : ℝ) (p : ℝ×ℝ) :=
  let τ := p.1
  let x := p.2
  let z := V-ε*τ*x
  let m := dilationMu U z w x
  let a := arcsin (sqrt (dilationSigma U z x))
  sqrt (U^2+z^2)/sqrt (1+w^2)-2*ν*completeGap m-
    ε*τ*(firstIntegral (sqrt m) a-secondIntegral (sqrt m) a)

theorem dilation_residual_reflection (U V w ν ε τ x : ℝ) :
    dilationResidual U V w ν (-ε) (τ,x)=dilationResidual U V w ν ε (-τ,x) := by
  simp [dilationResidual]

theorem dilation_residual_zero_slice {U V : ℝ} (hu : 0<U) (hv : 0<V) (w ν ε : ℝ)
    {x : ℝ} (hx : 0<x) :
    let R := sqrt (U^2+V^2)
    dilationResidual U V w ν ε (0,x)=R/sqrt (1+w^2)-
      2*ν*completeGap (limitingModulus (U/R) (V/R) w x) := by
  intro R
  simp only [dilationResidual,mul_zero,zero_mul,sub_zero]
  rw [show dilationMu U V w x=limitingModulus (U/R) (V/R) w x from
    (dilation_zero_scale hu hv hx).1]

theorem dilation_residual_analytic {U V w ν ε x : ℝ} (hu : 0<U) (hv : 0<V)
    (hx : x∈Ioo (0:ℝ) 1) (hm : dilationMu U V w x∈Ioo (0:ℝ) 1) :
    ContDiffAt ℝ ω (dilationResidual U V w ν ε) (0,x) := by
  let p : ℝ×ℝ := (0,x)
  let z := fun y : ℝ×ℝ => V-ε*y.1*y.2
  let σ := fun y : ℝ×ℝ => dilationSigma U (z y) y.2
  let μ := fun y : ℝ×ℝ => dilationMu U (z y) w y.2
  let κ := fun y => sqrt (μ y)
  let α := fun y => arcsin (sqrt (σ y))
  have z0 : z p=V := by simp [z,p]
  have mm : μ p∈Ioo (0:ℝ) 1 := by dsimp only [μ]; rwa [z0]
  have den : 0<U^2*x^2+V^2 := by positivity
  have sig : σ p∈Ioo (0:ℝ) 1 := by
    dsimp only [σ,dilationSigma]; rw [z0]
    change 0<x^2*(U^2+V^2)/(U^2*x^2+V^2) ∧ _
    refine ⟨div_pos (mul_pos (sq_pos_of_pos hx.1) (by positivity)) den, (div_lt_one den).mpr ?_⟩
    nlinarith [mul_pos (sq_pos_of_pos hv) (show 0<1-x^2 by nlinarith [hx.1,hx.2])]
  have Z : ContDiffAt ℝ ω z p := by unfold z; fun_prop
  have D : ContDiffAt ℝ ω σ p := by
    unfold σ dilationSigma; fun_prop (disch := simpa [p,z] using den.ne')
  have M : ContDiffAt ℝ ω μ p := by
    change ContDiffAt ℝ ω (fun y : ℝ×ℝ => (y.2^2+w^2)/((1+w^2)*σ y)) p
    fun_prop (disch := exact mul_ne_zero (by positivity) sig.1.ne')
  have Kd : ContDiffAt ℝ ω κ p := M.sqrt mm.1.ne'
  have sq := sq_sqrt sig.1.le
  have low := sqrt_pos.mpr sig.1
  have hi : sqrt (σ p)<1 := by nlinarith [sig.2]
  have arc : ContDiffAt ℝ ω Real.arcsin (sqrt (σ p)) :=
    contDiffAt_arcsin (by linarith) hi.ne
  have A : ContDiffAt ℝ ω α p := by
    exact (arc.comp p (D.sqrt sig.1.ne') : ContDiffAt ℝ ω (Real.arcsin ∘ (fun y => sqrt (σ y))) p)
  have kp : κ p∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr mm.1,by simpa [κ] using sqrt_lt_sqrt mm.1.le mm.2⟩
  have ell (f : (ℝ×ℝ) → ℝ) (Cf : ContDiffAt ℝ ω f p) :
      ContDiffAt ℝ ω (fun y => firstIntegral (κ y) (f y)-secondIntegral (κ y) (f y)) p := by
    obtain ⟨F,E⟩ := AnalyticElliptic.incomplete_analytic (w:=(κ p,f p)) kp
    exact (F.contDiffAt.comp p (Kd.prodMk Cf)).sub (E.contDiffAt.comp p (Kd.prodMk Cf))
  have rad : 0<U^2+z p^2 := by positivity
  have R : ContDiffAt ℝ ω (fun y => sqrt (U^2+z y^2)) p :=
    (contDiffAt_const.add (Z.pow 2)).sqrt rad.ne'
  exact ((R.div_const _).sub (contDiffAt_const.mul (ell (fun _ => π/2) contDiffAt_const))).sub
    (((contDiffAt_const.mul contDiffAt_fst)).mul (ell α A))

/-- A simple zero in the limiting modulus coordinate continues to a locally
unique analytic zero of the signed finite-scale residual. -/
theorem dilation_local_branch {U V w ν ε x : ℝ} (hu : 0<U) (hv : 0<V) (hn : 0<ν)
    (hx : x∈Ioo (0:ℝ) 1) :
    let R := sqrt (U^2+V^2)
    let L := limitingModulus (U/R) (V/R) w
    L x∈Ioo (0:ℝ) 1 → 2*ν*completeGap (L x)=R/sqrt (1+w^2) → deriv L x≠0 →
    ∃ g : ℝ → ℝ, g 0=x ∧ ContDiffAt ℝ ω g 0 ∧
      (∀ᶠ τ in 𝓝 0, dilationResidual U V w ν ε (τ,g τ)=0) ∧
      ∀ᶠ p in 𝓝 ((0,x) : ℝ×ℝ), dilationResidual U V w ν ε p=0 ↔ g p.1=p.2 := by
  intro R L hm hroot hs
  let H := dilationResidual U V w ν ε
  have H0 : H (0,x)=0 := by
    rw [show H (0,x)=_ from dilation_residual_zero_slice hu hv w ν ε hx.1, ←hroot, sub_self]
  have mm : dilationMu U V w x=L x := (dilation_zero_scale hu hv hx.1).1
  have smooth : ContDiffAt ℝ ω H (0,x) := dilation_residual_analytic hu hv hx (mm.symm ▸ hm)
  have dL : DifferentiableAt ℝ L x := by
    have xpos := hx.1
    unfold L limitingModulus
    fun_prop (disch := positivity)
  have gap := (Seam.drift_derivative hm).div_const 4
  have gap' : HasDerivAt completeGap (2*Floquet.E (sqrt (L x))/(1-L x)/4) (L x) := by
    apply gap.congr_of_eventuallyEq
    filter_upwards with q
    change K _-E _=4*(K _-E _)/4
    ring
  have slice := (((gap'.comp x dL.hasDerivAt).const_mul (2*ν)).const_sub (R/sqrt (1+w^2)))
  have eqn : (fun y => H (0,y)) =ᶠ[𝓝 x] (fun y => R/sqrt (1+w^2)-2*ν*completeGap (L y)) := by
    filter_upwards [lt_mem_nhds hx.1] with y hy
    exact dilation_residual_zero_slice hu hv w ν ε hy
  have ds := slice.congr_of_eventuallyEq eqn
  let D := fderiv ℝ H (0,x)
  have col := (smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x (0:ℝ)).prodMk (hasDerivAt_id' x))
  have Epos := completeSecond_ge_one (show sqrt (L x)∈Ioo (0:ℝ) 1 from
    ⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩)
  change 1≤Floquet.E (sqrt (L x)) at Epos
  have nz : D (0,1)≠0 := by
    rw [show D (0,1)=_ from col.unique ds]
    exact neg_ne_zero.mpr (mul_ne_zero (by positivity) (mul_ne_zero
      (div_ne_zero (div_ne_zero (by positivity) (sub_pos.mpr hm.2).ne') (by norm_num)) hs))
  have inv : (D.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (D (0,1)) nz),?_⟩
    ext; change 1*D (0,1)=D (0,1); rw [one_mul]
  refine ⟨_,smooth.implicitFunction_apply_self (by decide) inv,
    smooth.contDiffAt_implicitFunction (by decide) inv, ?_, ?_⟩
  · simpa only [H0] using smooth.eventually_apply_implicitFunction (by decide) inv
  · simpa only [H0] using smooth.eventually_apply_eq_iff_implicitFunction (by decide) inv

end JacobiConcrete.HalfTurn
