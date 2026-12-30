import SE2Conjugate.BoundaryAsymptote

noncomputable section
namespace SE2Inverse.Separatrix
open Set Real Filter Topology ContDiff

/-- The selected positive contact radius for each positive heading magnitude. -/
def tangentRadius (w : ℝ) :=
  if hw : 0<w then (unique_radial_tangent hw).choose else 0

def tangentSlope (w : ℝ) := heightAt (tangentRadius w,w)/tangentRadius w

def tangentIntercept (z : ℝ × ℝ) :=
  heightAt (z.2,z.1)-z.2*(fderiv ℝ heightAt (z.2,z.1) (1,0))

private theorem fiber_slope (V : ℝ) {w : ℝ} (hw : 0<w) :
    HasDerivAt (fun x => height x w hw) (fderiv ℝ heightAt (V,w) (1,0)) V := by
  have H := (height_analytic V hw).differentiableAt.hasFDerivAt.comp_hasDerivAt V
    ((hasDerivAt_id' V).prodMk (hasDerivAt_const V w))
  simpa [Function.comp_def,heightAt,rootAt,hw,height] using H

private theorem intercept_fiber (V : ℝ) {w : ℝ} (hw : 0<w) :
    tangentIntercept (w,V)=height V w hw-V*deriv (fun x => height x w hw) V := by
  rw [(fiber_slope V hw).deriv]
  simp [tangentIntercept,heightAt,rootAt,hw,height]

private theorem intercept_smooth (V : ℝ) {w : ℝ} (hw : 0<w) :
    ContDiffAt ℝ ω tangentIntercept (w,V) := by
  have A := height_analytic V hw
  have swap : ContDiffAt ℝ ω (fun z : ℝ×ℝ => (z.2,z.1)) (w,V) :=
    contDiffAt_snd.prodMk contDiffAt_fst
  have value := (A.contDiffAt (n:=ω)).comp (f:=fun z : ℝ×ℝ => (z.2,z.1)) (w,V) swap
  have rate := ((A.fderiv.contDiffAt (n:=ω)).comp (f:=fun z : ℝ×ℝ => (z.2,z.1)) (w,V) swap).clm_apply
    (contDiffAt_const (c:=((1,0):ℝ×ℝ)))
  exact value.sub (contDiffAt_snd.mul rate)

/-- The physical tangency equation has a simple zero: its radial derivative is strictly negative. -/
theorem radial_intercept_simple {w V : ℝ} (hw : 0<w) (hV : 0<V) :
    deriv (fun v => tangentIntercept (w,v)) V<0 := by
  let f := fun v => height v w hw
  have pos := radial_height_curvature hw hV.le
  have D : HasDerivAt f (deriv f V) V := (fiber_slope V hw).differentiableAt.hasDerivAt
  have DD := (differentiableAt_of_deriv_ne_zero pos.ne').hasDerivAt
  rw [funext (fun x => intercept_fiber x hw)]
  have v := (D.sub ((hasDerivAt_id' V).mul DD)).deriv
  change deriv (fun x => f x-x*deriv f x) V = _ at v
  rw [v]
  change deriv f V-(1*deriv f V+V*deriv (deriv f) V)<0
  linarith only [mul_pos hV pos]

private theorem radius_spec {w : ℝ} (hw : 0<w) :
    0<tangentRadius w ∧ tangentIntercept (w,tangentRadius w)=0 ∧
    ∀ x : ℝ, 0<x → tangentIntercept (w,x)=0 → x=tangentRadius w := by
  rw [tangentRadius,dif_pos hw]
  have H := (unique_radial_tangent hw).choose_spec
  refine ⟨H.1.1,?_,?_⟩
  · rw [intercept_fiber _ hw]
    exact sub_eq_zero.mpr H.1.2
  · intro x hx eq
    rw [intercept_fiber _ hw] at eq
    exact H.2 x ⟨hx,sub_eq_zero.mp eq⟩

/-- The unique positive radius and the corresponding minimum slope depend
real-analytically on the heading magnitude throughout (0,∞). -/
theorem radial_tangency_analytic {w : ℝ} (hw : 0<w) :
    AnalyticAt ℝ tangentRadius w ∧ AnalyticAt ℝ tangentSlope w := by
  let c := tangentRadius w
  have C := radius_spec hw
  have H := intercept_smooth c hw
  let L := fderiv ℝ tangentIntercept (w,c)
  have col := (H.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt c
    ((hasDerivAt_const c w).prodMk (hasDerivAt_id' c))
  have ne : L (0,1)≠0 := col.deriv.symm.trans_ne (radial_intercept_simple hw C.1).ne
  have inv : (L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L (0,1)) ne),?_⟩
    ext;change 1*L (0,1)=L (0,1);rw [one_mul]
  let g := H.implicitFunction (by decide) inv
  have start : g w=c := H.implicitFunction_apply_self _ inv
  have smooth : ContDiffAt ℝ ω g w := H.contDiffAt_implicitFunction _ inv
  have gpos := (continuousAt_const (y:=(0:ℝ))).eventually_lt smooth.continuousAt (start ▸ C.1 : 0<g w)
  have same : g =ᶠ[𝓝 w] tangentRadius := by
    filter_upwards [Ioi_mem_nhds hw,gpos,H.eventually_apply_implicitFunction (by decide) inv] with u hu up ue
    exact (radius_spec hu).2.2 _ up (ue.trans C.2.1)
  have R := smooth.analyticAt.congr same
  refine ⟨R,?_⟩
  apply ContDiffAt.analyticAt
  have P := (R.contDiffAt (n:=ω)).prodMk (contDiffAt_id (x:=w))
  exact (((height_analytic c hw).contDiffAt (n:=ω)).comp (f:=fun u => (tangentRadius u,u)) w P).div R.contDiffAt C.1.ne'

/-- The selected analytic slope is the global minimum of the actual polar slope. -/
theorem analytic_slope_is_minimum {w : ℝ} (hw : 0<w) :
    0<tangentRadius w ∧ 0<tangentSlope w ∧ tangentSlope w<w ∧
    tangentSlope w=raySlope w hw (tangentRadius w) ∧
    IsMinOn (raySlope w hw) (Ioi 0) (tangentRadius w) := by
  obtain ⟨c,hc,pos,upper,mn,stationary⟩ := ray_slope_minimum hw
  have D := ((fiber_slope c hw).div (hasDerivAt_id' c) hc.ne').deriv
  change deriv (raySlope w hw) c=_ at D
  rw [stationary] at D
  have zero := (div_eq_zero_iff.mp D.symm).resolve_right (pow_ne_zero 2 hc.ne')
  have hit : tangentIntercept (w,c)=0 := by
    rw [intercept_fiber _ hw,(fiber_slope c hw).deriv]
    linarith
  have atc := (radius_spec hw).2.2 c hc hit
  have eq : tangentSlope w=raySlope w hw (tangentRadius w) := by
    simp [tangentSlope,raySlope,heightAt,rootAt,hw,height]
  rw [eq,←atc]
  exact ⟨hc,pos,upper,rfl,mn⟩

end SE2Inverse.Separatrix
