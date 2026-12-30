import SE2Conjugate.UpperEdgeBounds
import SE2Conjugate.FirstTimeAtlas
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

noncomputable section
open Real Set Filter
open scoped Topology
namespace JacobiConcrete
open FirstRoot AmplitudeChart

/-- On a fixed circle of normalized phases, the largest first time is the
upper seam. Compactness gives continuity even at the change of endpoint. -/
theorem continuous_upper_time : Continuous (fun k : Modulus => (full k k.2.1 k.2.2).p1) := by
  let f (k : Modulus) (t : AddCircle (1:ℝ)) := rootOnTurns (k,t)
  have C : Continuous (fun k => sSup (f k '' univ)) :=
    isCompact_univ.continuous_sSup (f := f) continuous_rootOnTurns
  convert C using 1
  funext k
  let J := full k k.2.1 k.2.2
  have Kp : 0<2*K k := by linarith [show 0<K k from J.K_pos]
  have range_eq : range (f k)=range J.firstRoot := by
    ext x; constructor
    · rintro ⟨t,rfl⟩
      obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective t
      exact ⟨2*K k*y,rfl⟩
    · rintro ⟨y,rfl⟩
      refine ⟨((y/(2*K k) : ℝ) : AddCircle (1:ℝ)),?_⟩
      change J.firstRoot (2*K k*(y/(2*K k)))=_
      rw [show 2*K k*(y/(2*K k))=y by field_simp [show K k≠0 from J.K_pos.ne']]
  rw [image_univ,range_eq,J.first_root_range,csSup_Icc J.p0_lt_p1.le]

def edgeAmplitude (k : ℝ) := if h : k∈Ioo (0:ℝ) 1 then
  amplitude k h.1 h.2 (full k h.1 h.2).p1 else 0

theorem continuous_edge_amplitude : ContinuousOn edgeAmplitude (Ioo (0:ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let src (k : Modulus) : V3 := ![0,(k:ℝ)*(full k k.2.1 k.2.2).p1,k.1]
  have c : Continuous src := by
    apply continuous_pi; intro i
    fin_cases i <;> simp [src]
    · exact continuous_const
    · exact continuous_subtype_val.mul continuous_upper_time
    · exact continuous_subtype_val
  apply continuous_iff_continuousAt.mpr; intro k
  have h := (continuous_apply 0).continuousAt.comp
    ((inverse_source_strict (src k) k.2.1 k.2.2).continuousAt.comp c.continuousAt)
  convert h using 1
  funext y
  simp [edgeAmplitude,src,inverseSource,y.2.1,y.2.2,y.2.1.ne']

/-- The measured meridional slope evaluated at a variable amplitude. -/
def edgeHeight (k A : ℝ) :=
  let q := firstIntegral k A-secondIntegral k A
  k/sqrt (1-k^2)*((-cos A*q-speed k A*sin A)/q)

theorem upper_slope_graph {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    upperPatchSlope k=edgeHeight k (edgeAmplitude k) := by
  let J := full k hk.1 hk.2
  rw [upperPatchSlope,dif_pos hk,J.upper_slope_factor]
  simp only [edgeAmplitude,dif_pos hk,edgeHeight,integral_amplitude]
  let A := amplitude k hk.1 hk.2 J.p1
  let e := secondIntegral k A
  change k/_*((cos A*(e-J.p1)-speed k A*sin A)/(J.p1-e))=
    k/_*((-cos A*(J.p1-e)-speed k A*sin A)/(J.p1-e))
  rw [show cos A*(e-J.p1)= -cos A*(J.p1-e) by ring]
  rfl
end JacobiConcrete

namespace JacobiConcrete
private abbrev Z := ℝ × ℝ
private abbrev Chart := Z × Z
private def liftPoint (v : Z) : Chart :=
  (v,firstIntegral v.1 v.2,secondIntegral v.1 v.2)
private theorem strict_lift {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasStrictFDerivAt liftPoint (fderiv ℝ liftPoint (k,A)) (k,A) := by
  have H := (hasStrictFDerivAt_id (𝕜 := ℝ) (k,A)).prodMk
    ((hasStrictFDerivAt_firstIntegral k A hk.1 hk.2).prodMk (hasStrictFDerivAt_secondIntegral k A hk.1 hk.2))
  exact H.hasFDerivAt.fderiv ▸ H

private def constraint (z : Chart) :=
  let k := z.1.1; let A := z.1.2; let p := z.2.1; let e := z.2.2
  let d := speed k A
  sin A*(cos A*d*(p-2*e)+sin A*(d^2+e*(p-e)))
private def height (z : Chart) :=
  let k := z.1.1; let A := z.1.2; let q := z.2.1-z.2.2
  k/sqrt (1-k^2)*((-cos A*q-speed k A*sin A)/q)

theorem upper_constraint_strict {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let X := Function.uncurry upperEdgeX
    HasStrictFDerivAt X (fderiv ℝ X (k,A)) (k,A) := by
  intro X
  have c : ContDiffAt ℝ 1 constraint (liftPoint (k,A)) := by
    unfold constraint speed; dsimp only
    fun_prop (disch := exact (radicand_pos k hk.1 hk.2 A).ne')
  have H := (c.hasStrictFDerivAt one_ne_zero).comp (k,A) (strict_lift hk)
  exact H.hasFDerivAt.fderiv ▸ H

theorem upper_height_strict {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hq : firstIntegral k A≠secondIntegral k A) :
    let H := Function.uncurry edgeHeight
    HasStrictFDerivAt H (fderiv ℝ H (k,A)) (k,A) := by
  intro H
  have hr : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have c : ContDiffAt ℝ 1 height (liftPoint (k,A)) := by
    unfold height speed; dsimp only
    fun_prop (disch := first | exact (radicand_pos k hk.1 hk.2 A).ne' | exact (sqrt_pos.mpr hr).ne' | exact hr.ne' | exact sub_ne_zero.mpr hq)
  have D := (c.hasStrictFDerivAt one_ne_zero).comp (k,A) (strict_lift hk)
  exact D.hasFDerivAt.fderiv ▸ D

private theorem edge_q_ne {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    firstIntegral k (edgeAmplitude k)≠secondIntegral k (edgeAmplitude k) := by
  rw [← sub_ne_zero,edgeAmplitude,dif_pos hk,integral_amplitude]
  let J := full k hk.1 hk.2
  exact (J.toJacobiInit.q_pos (J.p0_pos.trans J.p0_lt_p1)).ne'

theorem upper_slope_continuous : ContinuousOn upperPatchSlope (Ioo (0:ℝ) 1) := by
  intro k hk
  have c := continuous_edge_amplitude.continuousAt (Ioo_mem_nhds hk.1 hk.2)
  have pair : ContinuousAt (fun x : ℝ => (x,edgeAmplitude x)) k := continuousAt_id.prodMk c
  have D := upper_height_strict hk (edge_q_ne hk)
  apply ContinuousAt.continuousWithinAt
  have E : upperPatchSlope =ᶠ[𝓝 k] (fun x => edgeHeight x (edgeAmplitude x)) :=
    Filter.Eventually.mono (Ioo_mem_nhds hk.1 hk.2) (fun _ hx => upper_slope_graph hx)
  exact ((show ContinuousAt (Function.uncurry edgeHeight ∘ fun x => (x,edgeAmplitude x)) k from
    ContinuousAt.comp (g := Function.uncurry edgeHeight) D.continuousAt pair)).congr_of_eventuallyEq E

private theorem edge_zero_near {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (sc : 2*secondIntegral k (π/2)<K k) :
    ∀ᶠ x in 𝓝 k, upperEdgeX x (edgeAmplitude x)=0 := by
  have C := ((hasDerivAt_completeSecond k hk.1 hk.2).continuousAt.const_mul 2).eventually_lt
    (hasDerivAt_K k hk.1 hk.2).continuousAt sc
  filter_upwards [Ioo_mem_nhds hk.1 hk.2,C] with x hx h
  simpa only [edgeAmplitude,dif_pos hx] using (upper_edge_transverse hx h).1

private theorem slope_y_deriv (f : Z → ℝ) (k A : ℝ) (D : DifferentiableAt ℝ f (k,A)) :
    deriv (fun y => f (k,y)) A=fderiv ℝ f (k,A) (0,1) := by
  have H := D.hasFDerivAt.comp_hasDerivAt A ((hasDerivAt_const A k).prodMk (hasDerivAt_id' A))
  exact H.deriv

theorem moving_edge_differentiable {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (sc : 2*secondIntegral k (π/2)<K k) :
    DifferentiableAt ℝ edgeAmplitude k := by
  let X := Function.uncurry upperEdgeX
  let A := edgeAmplitude k
  let D := fderiv ℝ X (k,A)
  have H := upper_constraint_strict (A := A) hk
  have dy := (upper_edge_transverse hk sc).2.2
  have ne : D (0,1)≠0 := by
    rw [← slope_y_deriv X k A H.differentiableAt]
    simpa [A,edgeAmplitude,hk,X] using dy.ne
  have inv : (D.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (D (0,1)) ne),?_⟩
    ext
    change 1*D (0,1)=D (0,1)
    rw [one_mul]
  have Z0 := edge_zero_near hk sc
  have ct := continuous_edge_amplitude.continuousAt (Ioo_mem_nhds hk.1 hk.2)
  have C : ContinuousAt (fun x : ℝ => (x,edgeAmplitude x)) k := continuousAt_id.prodMk ct
  have eq := C.tendsto.eventually (H.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv)
  apply (H.hasStrictFDerivAt_implicitFunctionOfProdDomain inv).differentiableAt.congr_of_eventuallyEq
  filter_upwards [eq,Z0] with x h z
  exact (h.mp (z.trans Z0.self_of_nhds.symm)).symm

/-- Differentiate the constraint and the height on the actual endpoint,
eliminating the unknown derivative of its amplitude. -/
theorem moving_upper_derivative {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (sc : 2*secondIntegral k (π/2)<K k) :
    let v := (k,edgeAmplitude k)
    let X := fderiv ℝ (Function.uncurry upperEdgeX) v
    let H := fderiv ℝ (Function.uncurry edgeHeight) v
    HasDerivAt upperPatchSlope ((H (1,0)*X (0,1)-H (0,1)*X (1,0))/X (0,1)) k ∧ X (0,1)<0 := by
  intro v X H
  have xa := upper_constraint_strict (A := edgeAmplitude k) hk
  have ha := upper_height_strict hk (edge_q_ne hk)
  have d := moving_edge_differentiable hk sc
  have curve := (hasDerivAt_id' k).prodMk d.hasDerivAt
  have T := xa.hasFDerivAt.comp_hasDerivAt k curve
  have U := ha.hasFDerivAt.comp_hasDerivAt k curve
  have eq := edge_zero_near hk sc
  have zeroSlope : X (1,deriv edgeAmplitude k)=0 := by
    have eq0 : (fun x => upperEdgeX x (edgeAmplitude x)) =ᶠ[𝓝 k] (fun _ => (0:ℝ)) := eq
    have H0 := T.congr_of_eventuallyEq eq0.symm
    exact H0.deriv.symm.trans (deriv_const _ _)
  have split (L : Z →L[ℝ] ℝ) (t : ℝ) : L (1,t)=L (1,0)+t*L (0,1) := by
    rw [show ((1,t):Z)=(1,0)+t • ((0,1):Z) by ext <;> simp,map_add,map_smul]; rfl
  have neg : X (0,1)<0 := by
    rw [← slope_y_deriv (Function.uncurry upperEdgeX) k (edgeAmplitude k) xa.differentiableAt]
    simpa [edgeAmplitude,hk] using (upper_edge_transverse hk sc).2.2
  refine ⟨?_,neg⟩
  have E : upperPatchSlope =ᶠ[𝓝 k] (fun x => edgeHeight x (edgeAmplitude x)) :=
    Filter.Eventually.mono (Ioo_mem_nhds hk.1 hk.2) (fun _ hx => upper_slope_graph hx)
  apply (U.congr_of_eventuallyEq E).congr_deriv
  change H (1,deriv edgeAmplitude k)=_
  rw [split] at zeroSlope ⊢
  apply (eq_div_iff neg.ne).2
  linear_combination H (0,1)*zeroSlope
end JacobiConcrete
