import SE2Conjugate.FixedCellCoordinate
import SE2Conjugate.RayDerivatives
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete JacobiConcrete.Seam Boundary
open scoped Topology ContDiff

def armCorrection (a b u v : ℝ) (p : ℝ×ℝ) :=
  u*shortIntegral (sin (localAngle a p)) (localModulus a b p)-
  v*shortIntegral (sin (localAngle b p)) (localModulus a b p)

def armEquation (a b u v j : ℝ) (p : ℝ×ℝ) :=
  cellCoordinate (localModulus a b p)-
  expNegInvGlue (2*j*p.2/sqrt (1-(p.1*p.2)^2))*exp (-armCorrection a b u v p/(2*j))

private theorem arm_strict {a b u v j x : ℝ} (nx : x≠0)
    (sa : |sin a|<1) (sb : |sin b|<1)
    (unit : modulus (sin a^2) (sin b^2) x=1) :
    ∃ D : (ℝ×ℝ) →L[ℝ] ℝ, HasStrictFDerivAt (armEquation a b u v j) D (x,0) := by
  let p : ℝ×ℝ := (x,0)
  have angle (c : ℝ) : ContDiffAt ℝ ∞ (localAngle c) p := by
    have mul : ContDiffAt ℝ ∞ (fun q : ℝ×ℝ => q.1*q.2) p := by fun_prop
    have arc := (contDiffAt_arcsin (n:=∞) (by simp [p] : p.1*p.2≠ -1) (by simp [p] : p.1*p.2≠1)).comp p mul
    exact (contDiffAt_const (c:=c)).sub arc
  have smooth : ContDiffAt ℝ ∞ (localModulus a b) p := by
    unfold localModulus modulus
    have A := angle a
    have B := angle b
    fun_prop (disch := exact pow_ne_zero 2 nx)
  have m1 : localModulus a b p=1 := by simpa [p,localModulus,localAngle] using unit
  have coord := (m1 ▸ cell_coordinate_strict : HasStrictDerivAt cellCoordinate _ (localModulus a b p)).comp_hasStrictFDerivAt p (smooth.hasStrictFDerivAt (by simp))
  have short (c : ℝ) (hc : |sin c|<1) : ∃ D : (ℝ×ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun q => shortIntegral (sin (localAngle c q)) (localModulus a b q)) D p := by
    have inside : sin c^2<1 := by nlinarith [sq_abs (sin c),mul_pos (sub_pos.mpr hc) (show 0<1+|sin c| by positivity)]
    have arg := (smooth.hasStrictFDerivAt (by simp)).prodMk ((angle c).sin.hasStrictFDerivAt (by simp))
    have atp : (localModulus a b p,sin (localAngle c p))=(1,sin c) := by simp [m1,p,localAngle]
    have h := short_joint_derivative inside inside
    rw [←atp] at h
    exact ⟨_,h.comp p arg⟩
  obtain ⟨_,A⟩ := short a sa
  obtain ⟨_,B⟩ := short b sb
  have Q := ((hasStrictFDerivAt_const (𝕜:=ℝ) u p).mul A).sub ((hasStrictFDerivAt_const (𝕜:=ℝ) v p).mul B)
  have fac : ContDiffAt ℝ 1 (fun q : ℝ×ℝ => expNegInvGlue (2*j*q.2/sqrt (1-(q.1*q.2)^2))) p := by
    apply expNegInvGlue.contDiff.contDiffAt.comp
    fun_prop (disch := norm_num [p])
  have arg := (hasStrictFDerivAt_const (𝕜:=ℝ) (-(2*j)⁻¹) p).mul Q
  have ex := (hasStrictDerivAt_exp _).comp_hasStrictFDerivAt p arg
  have H := coord.sub ((fac.hasStrictFDerivAt (by norm_num)).mul ex)
  refine ⟨_,H.congr_of_eventuallyEq (f₁:=armEquation a b u v j) ?_⟩
  filter_upwards with q
  dsimp [armEquation,armCorrection,Function.comp_def];ring_nf

/-- At each simple limiting cut the desingularized fixed-cell equation
has exactly one nearby branch, differentiable in inverse radius. -/
theorem fixed_cell_implicit_branch {a b u v j x : ℝ} (nx : x≠0)
    (sa : |sin a|<1) (sb : |sin b|<1)
    (unit : modulus (sin a^2) (sin b^2) x=1)
    (transverse : modulusSlope (sin a^2) (sin b^2) x≠0) :
    ∃ g : ℝ→ℝ, g 0=x ∧ DifferentiableAt ℝ g 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), armEquation a b u v j (g s,s)=0) ∧
      ∀ᶠ p : ℝ×ℝ in 𝓝 (x,0), armEquation a b u v j p=0 ↔ g p.2=p.1 := by
  let G := fun q : ℝ×ℝ => armEquation a b u v j (q.2,q.1)
  obtain ⟨_,strict⟩ := arm_strict (u:=u) (v:=v) (j:=j) nx sa sb unit
  have sw : ContDiffAt ℝ ∞ (fun q : ℝ×ℝ => (q.2,q.1)) (0,x) := by fun_prop
  let D := fderiv ℝ G (0,x)
  have H : HasStrictFDerivAt G D (0,x) := by
    have h := strict.comp (0,x) (sw.hasStrictFDerivAt (by simp))
    dsimp [D,G];rw [h.hasFDerivAt.fderiv];exact h
  have slice (z : ℝ) : G (0,z)=cellCoordinate (modulus (sin a^2) (sin b^2) z) := by
    simp [G,armEquation,localModulus,localAngle]
  have zero : G (0,x)=0 := by simp [slice,unit,cellCoordinate]
  have col := H.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x (0:ℝ)).prodMk (hasDerivAt_id' x))
  have rate := (unit ▸ cell_coordinate_strict : HasStrictDerivAt cellCoordinate _ (modulus (sin a^2) (sin b^2) x)).hasDerivAt.comp x (ray_first_derivative _ _ nx)
  have eq : D (0,1)= -exp (-driftEndpoint/2)*modulusSlope (sin a^2) (sin b^2) x := by
    rw [←show deriv (fun z => G (0,z)) x=D (0,1) from col.deriv]
    simp_rw [slice];exact rate.deriv
  have inv : (D.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (D (0,1)) (eq ▸ mul_ne_zero (neg_ne_zero.mpr (exp_ne_zero _)) transverse)),?_⟩
    ext;change 1*D (0,1)=D (0,1);rw [one_mul]
  let g := H.implicitFunctionOfProdDomain inv
  have matchG := H.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv
  refine ⟨g,matchG.self_of_nhds.mp rfl,(H.hasStrictFDerivAt_implicitFunctionOfProdDomain inv).differentiableAt,?_,?_⟩
  · exact (H.eventually_apply_implicitFunctionOfProdDomain inv).mono fun _ h => h.trans zero
  · have swap : Tendsto (fun p : ℝ×ℝ => (p.2,p.1)) (𝓝 (x,0)) (𝓝 (0,x)) := continuousAt_snd.prodMk continuousAt_fst
    exact (swap.eventually matchG).mono fun p h => zero ▸ h
end SE2Inverse.RayProfile
