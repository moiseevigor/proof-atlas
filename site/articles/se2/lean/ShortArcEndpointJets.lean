import SE2Conjugate.ShortArcMotion

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set Filter JacobiConcrete
open scoped Topology

private theorem angular_circles (I : Trial) {t : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2)
    (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    T.f-T.g=T.B ∧ T.f^2+sin (t/2)^2=T.m ∧ T.g^2+sin (t/2-I.θ)^2=T.m := by
  have e := angle_circles (angleTrial I t) adm.1
  rw [show arctan (angleTrial I t).z=t/2 from arctan_tan low high] at e
  exact e

private theorem near_chart (I : Trial) {t : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2)
    (adm : (angleTrial I t).Admissible) :
    ∀ᶠ v in 𝓝 t, v/2∈Ioo (-(π/2)) (π/2) ∧ (angleTrial I v).Admissible := by
  have a : ContinuousAt (fun v : ℝ => tan (v/2)) t := by
    simp only [tan_eq_sin_div_cos];fun_prop (disch := exact (cos_pos_of_mem_Ioo ⟨low,high⟩).ne')
  have angles : ∀ᶠ v in 𝓝 t, v/2∈Ioo (-(π/2)) (π/2) :=
    ((continuous_id.div_const (2:ℝ)).continuousAt) (Ioo_mem_nhds low high)
  have domain : ∀ᶠ v in 𝓝 t, (angleTrial I v).Admissible := a (I.slopeDomain_open.mem_nhds adm)
  exact angles.and domain

def shortArcR (I : Trial) (v : ℝ) :=
  (shortArcProduct I.θ v-shortArcProduct 0 v)/(angleTrial I v).B

theorem short_arc_cosine_rates (I : Trial) {t : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2)
    (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I
    let z := (T t).A/(T t).B
    let r := shortArcR I t
    HasDerivAt (fun v => (T v).f) ((r+z*(T t).g)/2) t ∧
    HasDerivAt (fun v => (T v).g) ((r+z*(T t).f)/2) t := by
  intro T z r
  let D := fun v : ℝ => sin (v/2-I.θ)^2-sin (v/2)^2
  have dt := (hasDerivAt_id' t).div_const 2
  have dD : HasDerivAt D (shortArcProduct I.θ t-shortArcProduct 0 t) t := by
    apply (((dt.sub_const I.θ).sin.pow 2).sub (dt.sin.pow 2)).congr_deriv
    simp only [shortArcProduct,sub_zero];ring
  have bn : (T t).B≠0 := div_ne_zero adm.1 (T t).h_pos.ne'
  have circles := angular_circles I low high adm
  have germ : ∀ᶠ v in 𝓝 t, (T v).f-(T v).g=(T v).B ∧
      D v=((T v).f+(T v).g)*(T v).B ∧ (T v).B≠0 := by
    filter_upwards [near_chart I low high adm] with v hv
    obtain ⟨b,f,g⟩ := angular_circles I hv.1.1 hv.1.2 hv.2
    refine ⟨b,?_,div_ne_zero hv.2.1 (T v).h_pos.ne'⟩
    rw [←b]; dsimp only [D,T];linear_combination g-f
  obtain ⟨_,dB⟩ := short_arc_ratio_rates I low high adm
  have sumRate : HasDerivAt (fun v => D v/(T v).B)
      (r+((T t).f+(T t).g)*z/2) t := by
    apply (dD.div dB bn).congr_deriv
    rw [germ.self_of_nhds.2.1]; change _ = (shortArcProduct I.θ t-shortArcProduct 0 t)/(T t).B+_
    change ((shortArcProduct I.θ t-shortArcProduct 0 t)*(T t).B-(((T t).f+(T t).g)*(T t).B)*(- (T t).B*z/2))/(T t).B^2=_
    field_simp [bn];ring
  constructor
  · apply (((sumRate.add dB).div_const 2).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [germ] with v ⟨b,e,n⟩
      change _=(D v/(T v).B+(T v).B)/2
      rw [e,mul_div_cancel_right₀ _ n,←b];ring
    · change (r+((T t).f+(T t).g)*z/2+(-(T t).B*z/2))/2=_
      rw [←circles.1];ring
  · apply (((sumRate.sub dB).div_const 2).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [germ] with v ⟨b,e,n⟩
      change _=(D v/(T v).B-(T v).B)/2
      rw [e,mul_div_cancel_right₀ _ n,←b];ring
    · change (r+((T t).f+(T t).g)*z/2-(-(T t).B*z/2))/2=_
      rw [←circles.1];ring

/-- Physical angular derivatives of all three endpoint coefficients of
the critical cubic. The proof uses the difference of the endpoint circles. -/
theorem short_arc_coefficient_rates (I : Trial) {t : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2)
    (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I
    let r := shortArcR I
    let χ := fun v => (T v).f*(T v).g
    let g := fun v => shortArcProduct 0 v+(T v).f*r v
    let h := fun v => r v^2+1-2*(T v).m+(T v).f^2+χ v+(T v).g^2
    let u := (T t).f+(T t).g
    let z := (T t).A/(T t).B
    HasDerivAt χ ((u*r t+(u^2-2*χ t)*z)/2) t ∧
    HasDerivAt g ((1-2*(T t).m-2*χ t+r t^2+u*r t*z)/2) t ∧
    HasDerivAt h (-2*g t-u*r t/2+z*(r t^2+u^2/2-χ t)) t := by
  intro T r χ g h u z
  obtain ⟨df,dv⟩ := short_arc_cosine_rates I low high adm
  have dr := short_arc_endpoint_rate I low high adm
  change HasDerivAt r (-u+r t*z/2) t at dr
  change HasDerivAt (fun v => (T v).f) ((r t+z*(T t).g)/2) t at df
  change HasDerivAt (fun v => (T v).g) ((r t+z*(T t).f)/2) t at dv
  have dt := (hasDerivAt_id' t).div_const 2
  have dm : HasDerivAt (fun v => (T v).m) (g t+χ t*z) t := by
    apply (((df.pow 2).add (dt.sin.pow 2)).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [near_chart I low high adm] with v hv
      exact (angular_circles I hv.1.1 hv.1.2 hv.2).2.1.symm
    · simp only [g,χ,shortArcProduct,sub_zero];ring
  have dχ : HasDerivAt χ ((u*r t+(u^2-2*χ t)*z)/2) t := by
    apply (df.mul dv).congr_deriv;dsimp only [χ,u];ring
  refine ⟨dχ,?_,?_⟩
  · have dq : HasDerivAt (shortArcProduct 0) ((cos (t/2)^2-sin (t/2)^2)/2) t := by
      change HasDerivAt (fun v : ℝ => sin (v/2-0)*cos (v/2-0)) _ t
      simp only [sub_zero]
      apply (dt.sin.mul dt.cos).congr_deriv;ring
    apply (dq.add (df.mul dr)).congr_deriv
    have circ := (angular_circles I low high adm).2.1
    change (T t).f^2+sin (t/2)^2=(T t).m at circ
    dsimp only [u,χ]
    linear_combination (cos_sq_add_sin_sq (t/2))/2-circ
  · apply ((((((dr.pow 2).add_const 1).sub (dm.const_mul 2)).add (df.pow 2)).add dχ).add (dv.pow 2)).congr_deriv
    dsimp only [u,χ,g];ring

end SE2Inverse.Trial.Chart
