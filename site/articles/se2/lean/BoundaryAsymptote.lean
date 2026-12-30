import SE2Conjugate.RadialConvexity
import SE2Conjugate.SeparatrixExclusion

noncomputable section
namespace SE2Inverse.Separatrix
open Set Real Filter Topology Asymptotics

private theorem height_reg (V : ℝ) {w : ℝ} (hw : 0<w) :
    DifferentiableAt ℝ (fun v => height v w hw) V := by
  have H := (height_analytic V hw).differentiableAt.hasFDerivAt.comp_hasDerivAt V
    ((hasDerivAt_id' V).prodMk (hasDerivAt_const V w))
  simpa [Function.comp_def,heightAt,rootAt,hw,height] using H.differentiableAt

/-- An explicit remainder bound for the slant asymptote at fixed positive heading. -/
theorem height_asymptote_bound {V w : ℝ} (hV : 1≤V) (hw : 0<w) :
    0<height V w hw-w*(V-1) ∧ height V w hw-w*(V-1) ≤
      w*(16*w^2+4)*(1+w)*V*exp (-2*V) := by
  let p := parameter V w hw
  have v0 : 0<V := by linarith
  have pv := (le_abs_self V).trans_lt (parameter_bounds V hw).1
  change V<p at pv
  have hp := v0.trans pv
  have sp := sinh_pos_iff.mpr hp
  have ep := exp_pos p
  have E := exp_pos (-p)
  have ss : exp p ≤ 4*sinh p := by
    rw [sinh_eq]
    have e1 := exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)
    linarith [add_one_le_exp p]
  have U := (parameter_bounds V hw).2.2
  change p ≤ sqrt (V^2+w^2) at U
  have up : p ≤ (1+w)*V := by
    have B : sqrt (V^2+w^2)≤V+w := (sqrt_le_iff).mpr ⟨by linarith,by nlinarith [mul_nonneg v0.le hw.le]⟩
    nlinarith only [U,B,mul_nonneg hw.le (sub_nonneg.mpr hV)]
  have root := (graph_root_unique V hw).choose_spec.1.2
  change V^2/p^2+w^2/(sinh p)^2=1 at root
  have drift : p-V ≤ p*(w^2/(sinh p)^2) := by
    have id : (p-V)*(p+V)=p^2*(w^2/(sinh p)^2) := by
      field_simp [sp.ne',hp.ne'] at root ⊢
      linarith only [root]
    by_contra! less
    nlinarith only [id,mul_lt_mul_of_pos_left less hp,mul_nonneg (sub_nonneg.mpr pv.le) v0.le]
  have inv : 1/sinh p ≤ 4*exp (-p) := by
    rw [exp_neg]
    apply (div_le_iff₀ sp).mpr
    field_simp [ep.ne']
    linarith only [ss]
  have d2 : w^2/(sinh p)^2 ≤ w^2*(16*(exp (-p))^2) := by
    have sq := pow_le_pow_left₀ (one_div_nonneg.mpr sp.le) inv 2
    rw [div_pow,one_pow] at sq
    calc _ = w^2*(1/(sinh p)^2) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [sq]) (sq_nonneg _)
  have H : profile p-(p-1)=p*exp (-p)*(1/sinh p) := by
    have e : cosh p-sinh p=exp (-p) := by rw [cosh_eq,sinh_eq];ring
    unfold profile
    field_simp [sp.ne']
    linear_combination p*e
  have main : profile p-(V-1)≤ (16*w^2+4)*p*(exp (-p))^2 := by
    nlinarith only [H,drift,mul_le_mul_of_nonneg_left d2 hp.le,
      mul_le_mul_of_nonneg_left inv (mul_pos hp E).le]
  have e2 : (exp (-p))^2≤exp (-2*V) := by
    rw [sq,←exp_add]
    apply exp_le_exp.mpr
    linarith
  refine ⟨sub_pos.mpr (ray_height_lower_line hw),?_⟩
  change w*profile p-w*(V-1)≤_
  have M := mul_le_mul_of_nonneg_left main hw.le
  have growth := mul_le_mul up e2 (sq_nonneg _) (by positivity)
  have factor : 0≤w*(16*w^2+4) := by positivity
  nlinarith only [M,mul_le_mul_of_nonneg_left growth factor]

/-- The height and its derivative have the paper's exponential remainder.
A unit backward secant transfers the height estimate to its derivative. -/
theorem height_slope_asymptote {w : ℝ} (hw : 0<w) :
    let f := fun v => height v w hw
    (fun V => f V-w*(V-1)) =O[atTop] (fun V => V*exp (-2*V)) ∧
    (fun V => deriv f V-w) =O[atTop] (fun V => V*exp (-2*V)) := by
  intro f
  let C := w*(16*w^2+4)*(1+w)
  have hc : 0<C := by dsimp [C];positivity
  constructor
  · apply isBigO_iff.mpr
    refine ⟨C,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with V hV
    have H := height_asymptote_bound hV hw
    simpa [f,C,Real.norm_eq_abs,abs_of_pos H.1,abs_of_pos (by linarith : 0<V),abs_of_pos (mul_pos (by linarith : 0<V) (exp_pos _)),mul_assoc] using H.2
  · apply isBigO_iff.mpr
    refine ⟨C*exp 2,?_⟩
    filter_upwards [eventually_ge_atTop (2:ℝ)] with V hv
    have H := height_asymptote_bound (V:=V-1) (by linarith) hw
    have S := (signed_height_strict_convex hw).slope_lt_deriv (mem_univ (V-1)) (mem_univ V)
      (by linarith) (height_reg V hw)
    rw [slope_def_field,show V-(V-1)=1 by ring,div_one] at S
    have diff : deriv f V-w<0 := sub_neg.mpr (height_slope_bound (V:=V) (by linarith) hw).2
    rw [Real.norm_eq_abs,abs_of_neg diff,Real.norm_eq_abs,abs_of_pos (mul_pos (by linarith : 0<V) (exp_pos _))]
    have B := H.2
    change _ ≤ C*(V-1)*exp (-2*(V-1)) at B
    rw [show -2*(V-1)=2+(-2*V) by ring, exp_add] at B
    have low := ray_height_lower_line (V:=V) hw
    change _ < deriv f V at S
    linarith only [S,low,B,mul_pos (mul_pos hc (exp_pos 2)) (exp_pos (-2*V))]

theorem ray_slope_endpoint_limits {w : ℝ} (hw : 0<w) :
    Tendsto (raySlope w hw) (𝓝[>] 0) atTop ∧ Tendsto (raySlope w hw) atTop (𝓝 w) := by
  constructor
  · have zero : 0<height 0 w hw := by
      obtain ⟨c,hc,_,_,chart⟩ := exterior_radial_crossing hw (le_refl w)
      have Z := chart 0 (le_refl 0)
      have ne : radialGap w w hw 0≠0 := fun e => hc.ne (Z.1.mp e)
      have nonpos := le_of_not_gt (fun e => (not_lt.mpr hc.le) (Z.2.mp e))
      simpa [radialGap] using (lt_of_le_of_ne nonpos ne)
    have lower := tendsto_inv_nhdsGT_zero.const_mul_atTop zero
    apply tendsto_atTop_mono' _ (f₁:=fun V : ℝ => height 0 w hw*V⁻¹) _ lower
    filter_upwards [self_mem_nhdsWithin] with V hV
    change 0<V at hV
    rw [←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ((height_strictMono hw (le_refl (0:ℝ)) hV.le hV).le) (le_of_lt hV)
  · have L : Tendsto (fun V : ℝ => w-w/V) atTop (𝓝 w) := by
      simpa using (tendsto_const_nhds (x:=w)).sub ((tendsto_const_nhds (x:=w)).div_atTop tendsto_id)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with V hv
      apply (le_div_iff₀ hv).mpr
      rw [sub_mul,div_mul_cancel₀ _ hv.ne']
      linarith [ray_height_lower_line (V:=V) hw]
    · filter_upwards [eventually_ge_atTop (2+w^2)] with V hv
      exact (div_le_iff₀ (by nlinarith [sq_nonneg w] : 0<V)).mpr (height_lt_asymptotic_line hw hv).le

/-- The intercept of the tangent line decreases strictly for positive V. -/
theorem tangent_intercept_falls {w : ℝ} (hw : 0<w) :
    let f := fun V => height V w hw
    StrictAntiOn (fun V => f V-V*deriv f V) (Ioi 0) := by
  intro f x hx y hy xy
  have H := (signed_height_strict_convex hw).slope_lt_deriv (mem_univ x) (mem_univ y) xy (height_reg y hw)
  rw [slope_def_field] at H
  have A := (div_lt_iff₀ (sub_pos.mpr xy)).mp H
  have B := mul_lt_mul_of_pos_left (radial_height_slope_rises hw hx hy xy) (show 0<x from hx)
  change f y-y*deriv f y < f x-x*deriv f x
  change f y-f x<deriv f y*(y-x) at A
  change x*deriv f x<x*deriv f y at B
  linarith

theorem unique_radial_tangent {w : ℝ} (hw : 0<w) :
    let f := fun V => height V w hw
    ∃! c : ℝ, 0<c ∧ f c=c*deriv f c := by
  intro f
  obtain ⟨c,hc,_,_,_,stationary⟩ := ray_slope_minimum hw
  have D := ((height_reg c hw).hasDerivAt.div (hasDerivAt_id' c) hc.ne').deriv
  change deriv (raySlope w hw) c = _ at D
  rw [stationary] at D
  have zero := (div_eq_zero_iff.mp D.symm).resolve_right (pow_ne_zero 2 hc.ne')
  have eq : f c=c*deriv f c := by dsimp [f];linarith
  refine ⟨c,⟨hc,eq⟩,?_⟩
  intro y h
  apply (tangent_intercept_falls hw).injOn h.1 hc
  change f y-y*deriv f y=f c-c*deriv f c
  rw [h.2,eq];ring

end SE2Inverse.Separatrix
