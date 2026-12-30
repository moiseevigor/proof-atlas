import SE2Conjugate.ShortArcEndpointJets

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real

/-- Eliminate radial motion from the two scaled amplitude coordinates.
This form also applies at a zero of the cosine. -/
theorem scaled_angle_rate {k a : ℝ → ℝ} {t dk da ds dc : ℝ}
    (hk : HasDerivAt k dk t) (ha : HasDerivAt a da t)
    (hs : HasDerivAt (fun v => k v * sin (a v)) ds t)
    (hc : HasDerivAt (fun v => k v * cos (a v)) dc t) :
    k t ^ 2 * da = k t * cos (a t) * ds - k t * sin (a t) * dc := by
  rw [hs.unique (hk.mul ha.sin), hc.unique (hk.mul ha.cos)]
  linear_combination -(k t ^ 2 * da) * sin_sq_add_cos_sq (a t)

/-- Weighted difference of the two amplitude rates under the moving endpoint
circle identities. Neither signed endpoint cosine occurs in a denominator. -/
theorem short_arc_amplitude_difference {k a b : ℝ → ℝ}
    {t dk da db c₀ c₁ d₀ d₁ B m z r : ℝ}
    (hk : HasDerivAt k dk t) (ha : HasDerivAt a da t) (hb : HasDerivAt b db t)
    (sa : HasDerivAt (fun v => k v * sin (a v)) (d₀/2) t)
    (sb : HasDerivAt (fun v => k v * sin (b v)) (d₁/2) t)
    (ca : HasDerivAt (fun v => k v * cos (a v)) ((r+z*c₁)/2) t)
    (cb : HasDerivAt (fun v => k v * cos (b v)) ((r+z*c₀)/2) t)
    (ac : k t * cos (a t) = c₀) (bc : k t * cos (b t) = c₁)
    (km : k t ^ 2 = m) (hm : m ≠ 0) (displacement : c₀-c₁=B)
    (speed₀ : d₀^2=1-m+c₀^2) (speed₁ : d₁^2=1-m+c₁^2)
    (chord : k t*sin (b t)*d₁-k t*sin (a t)*d₀=B*r) :
    let g := k t*sin (a t)*d₀+c₀*r
    let h := r^2+1-2*m+c₀^2+c₀*c₁+c₁^2
    d₁*db-d₀*da = -B*(h+m+g*z)/(2*m) := by
  intro g h
  have A := scaled_angle_rate hk ha sa ca
  have C := scaled_angle_rate hk hb sb cb
  rw [km, ac] at A
  rw [km, bc] at C
  rw [←displacement] at chord ⊢
  dsimp only [g,h]
  field_simp [hm]
  linear_combination 2*d₁*C - 2*d₀*A + c₁*speed₁ - c₀*speed₀ - (r+z*c₀)*chord


open Set Filter JacobiConcrete
open scoped Topology ContDiff

/-- On the physical principal chart there are ordered local amplitude lifts
for which the endpoint contribution to the elliptic derivative is explicit. -/
theorem physical_short_arc_amplitude_rate (I : Trial) {t : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I
    let m := fun q => (T q).m
    let k := sqrt (m t)
    let r := shortArcR I t
    let z := (T t).A/(T t).B
    let g := shortArcProduct 0 t+(T t).f*r
    let h := r^2+1-2*m t+(T t).f^2+(T t).f*(T t).g+(T t).g^2
    ∃ u v : ℝ → ℝ, ContDiffAt ℝ 1 u t ∧ ContDiffAt ℝ 1 v t ∧
      (∀ᶠ q in 𝓝 t, let J := T q; let K := sqrt (m q)
        v q-u q ∈ Ioo 0 (2*π) ∧ K*sin (u q)=J.z/J.h ∧ K*cos (u q)=J.f ∧
        K*sin (v q)=J.D/J.h ∧ K*cos (v q)=J.g) ∧
      speed k (v t)*deriv v t-speed k (u t)*deriv u t =
        -(T t).B*(h+m t+g*z)/(2*m t) := by
  intro T m k r z g h
  have ct : 0<cos (t/2) := cos_pos_of_mem_Ioo ⟨low,high⟩
  have zreg : ContDiffAt ℝ 1 (fun v => (T v).z) t := by
    change ContDiffAt ℝ 1 (fun v : ℝ => tan (v/2)) t
    simp only [tan_eq_sin_div_cos]
    fun_prop (disch := exact ct.ne')
  obtain ⟨u,v,du,dv,lifts⟩ := physical_level_local_lifts (T:=T) adm
    (contDiffAt_const (c:=I.x)) (contDiffAt_const (c:=I.y)) (contDiffAt_const (c:=I.θ)) zreg
  have coord := angle_trial_coordinates I low high
  have angle : ∀ᶠ q in 𝓝 t, q/2∈Ioo (-(π/2)) (π/2) :=
    ((continuous_id.div_const (2:ℝ)).continuousAt) (Ioo_mem_nhds low high)
  obtain ⟨_,gap,su,cu,sv,cv,lev⟩ := lifts.self_of_nhds
  have hm : m t∈Ioo (0:ℝ) 1 := adm.2.2.2
  have hk := (T t).modulus_mem adm
  have ct₁ : 0<cos (t/2-I.θ) := by
    rw [cos_sub,show cos (t/2)=1/(T t).h by
      rw [← arctan_tan low high]; exact cos_arctan _,←coord.1]
    have := div_pos adm.2.1 (T t).h_pos
    change 0<(cos I.θ+(T t).z*sin I.θ)/(T t).h at this
    convert this using 1; ring
  have sp (a o : ℝ) (hs : k*sin a=sin (t/2-o)) (hc : 0<cos (t/2-o)) :
      speed k a=cos (t/2-o) := by
    have H := speed_sq k a hk.1 hk.2
    have U := sin_sq_add_cos_sq (t/2-o)
    have V := congrArg (fun z : ℝ => z^2) hs
    have pos := speed_pos k hk.1 hk.2 a
    nlinarith only [H,U,V,hc,pos]
  have S₀ := su.trans coord.1
  have S₁ := sv.trans coord.2.1
  have d₀ : speed k (u t)=cos (t/2) := by simpa using sp (u t) 0 (by simpa using S₀) (by simpa using ct)
  have d₁ := sp (v t) I.θ S₁ ct₁
  have sineRate (o : ℝ) : HasDerivAt (fun q : ℝ => sin (q/2-o)) (cos (t/2-o)/2) t := by
    apply ((((hasDerivAt_id' t).div_const 2).sub_const o).sin).congr_deriv
    ring
  have axis₀ : HasDerivAt (fun q => sqrt (m q)*sin (u q)) (speed k (u t)/2) t := by
    rw [d₀]
    apply (show HasDerivAt (fun q : ℝ => sin (q/2)) (cos (t/2)/2) t by simpa using sineRate 0).congr_of_eventuallyEq
    filter_upwards [lifts,angle] with q h aq
    exact h.2.2.1.trans (angle_trial_coordinates I aq.1 aq.2).1
  have axis₁ : HasDerivAt (fun q => sqrt (m q)*sin (v q)) (speed k (v t)/2) t := by
    rw [d₁]
    apply (sineRate I.θ).congr_of_eventuallyEq
    filter_upwards [lifts,angle] with q h aq
    exact h.2.2.2.2.1.trans (angle_trial_coordinates I aq.1 aq.2).2.1
  have C : ContDiffAt ℝ 1 (fun q => (T q).C) t := by unfold Trial.C;change ContDiffAt ℝ 1 (fun q => I.x+I.y*(T q).z) t;fun_prop
  have D : ContDiffAt ℝ 1 (fun q => (T q).D) t := by unfold Trial.D;change ContDiffAt ℝ 1 (fun q => (T q).z*cos I.θ-sin I.θ) t;fun_prop
  have den : 2*(T t).C ≠ 0 := mul_ne_zero (by norm_num) adm.1
  have M : ContDiffAt ℝ 1 m t := by unfold m Trial.m;fun_prop (disch := first | exact den | positivity)

  have K := ((M.sqrt hm.1.ne').differentiableAt (by decide)).hasDerivAt
  obtain ⟨cf,cg⟩ := short_arc_cosine_rates I low high adm
  have E := angle_circles (T t) adm.1
  rw [show arctan (T t).z=t/2 from arctan_tan low high] at E
  have bn : (T t).B ≠ 0 := div_ne_zero adm.1 (T t).h_pos.ne'
  refine ⟨u,v,du,dv,?_,?_⟩
  · filter_upwards [lifts] with q H
    exact ⟨H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2.1,H.2.2.2.2.2.1⟩
  have U := cf.congr_of_eventuallyEq (lifts.mono fun q H => H.2.2.2.1)
  have V := cg.congr_of_eventuallyEq (lifts.mono fun q H => H.2.2.2.2.2.1)
  have R := short_arc_amplitude_difference K (du.differentiableAt (by decide)).hasDerivAt
    (dv.differentiableAt (by decide)).hasDerivAt axis₀ axis₁ U V cu cv
    (sq_sqrt hm.1.le) hm.1.ne' E.1
    (show (speed k (u t))^2 = 1-m t+(T t).f^2 by
      rw [d₀]; linarith only [E.2.1,sin_sq_add_cos_sq (t/2)])
    (show (speed k (v t))^2 = 1-m t+(T t).g^2 by
      rw [d₁]; have e : (T t).g^2+sin (t/2-I.θ)^2=m t := E.2.2
      linarith only [e,sin_sq_add_cos_sq (t/2-I.θ)]) (by
      rw [S₀,S₁,d₀,d₁]
      simp only [shortArcR,shortArcProduct,sub_zero]
      dsimp only [T] at bn ⊢
      field_simp [bn])
  dsimp only at R
  rw [S₀,d₀] at R
  rw [d₀]
  simpa only [h,g,r,z,shortArcProduct,sub_zero] using R

/-- The incomplete second-integral increment along arbitrary differentiable
moving endpoints, with the squared modulus as the parameter. -/
theorem short_arc_second_increment_rate {m a b : ℝ → ℝ} {md ad bd t : ℝ}
    (hm : m t ∈ Ioo (0:ℝ) 1) (M : HasDerivAt m md t)
    (A : HasDerivAt a ad t) (B : HasDerivAt b bd t) :
    let k := sqrt (m t)
    let Q := shortPrimitive (m t) (b t)-shortPrimitive (m t) (a t)
    HasDerivAt (fun q => secondIntegral (sqrt (m q)) (b q)-secondIntegral (sqrt (m q)) (a q))
      (speed k (b t)*bd-speed k (a t)*ad-Q*md/(2*m t)) t := by
  intro k Q
  have pos : 0<k := sqrt_pos.mpr hm.1
  have sq : k^2=m t := sq_sqrt hm.1.le
  have small : k<1 := by nlinarith only [pos,sq,hm.2]
  have atEnd {u : ℝ → ℝ} {ud : ℝ} (U : HasDerivAt u ud t) :
      HasDerivAt (fun q => secondIntegral (sqrt (m q)) (u q))
        ((secondIntegral k (u t)-firstIntegral k (u t))/k*(md/(2*k))+
          speed k (u t)*ud) t := by
    have path : HasDerivAt (fun q => (sqrt (m q),u q)) (md/(2*k),ud) t :=
      HasDerivAt.prodMk (M.sqrt hm.1.ne') U
    have H := (hasStrictFDerivAt_secondIntegral k (u t) pos small).hasFDerivAt.comp_hasDerivAt t path
    simpa only [integralDifferential_apply,secondModulusPrimitive,Function.comp_def] using H
  apply ((atEnd B).sub (atEnd A)).congr_deriv
  change _ = _ - ((firstIntegral k (b t)-secondIntegral k (b t))-
    (firstIntegral k (a t)-secondIntegral k (a t)))*md/(2*m t)
  rw [←sq]
  field_simp [pos.ne']
  ring

end SE2Inverse.Trial.Chart
