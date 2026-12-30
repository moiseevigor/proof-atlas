import SE2Conjugate.ShortArcIncrement
import SE2Conjugate.ShortArcCubic

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set Filter JacobiConcrete
open scoped Topology

private theorem chord (I : Trial) {t : ℝ} (adm : (angleTrial I t).Admissible) :
    (angleTrial I t).B*shortArcR I t=shortArcProduct I.θ t-shortArcProduct 0 t := by
  have B : (angleTrial I t).B≠0 := div_ne_zero adm.1 (angleTrial I t).h_pos.ne'
  unfold shortArcR;field_simp

/-- The factorization along the physical chart, before taking the derivative. -/
theorem short_arc_numerator_identity (I : Trial) {t : ℝ} (lo : -(π/2)<t/2)
    (hi : t/2<π/2) (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    let r := shortArcR I t
    let z := T.A/T.B
    let χ := T.f*T.g
    let g := shortArcProduct 0 t+T.f*r
    let h := r^2+1-2*T.m+T.f^2+χ+T.g^2
    physicalNumerator I t=T.B^2*(h+z*g)-T.B*(χ*z+g)*shortArcIncrement I t := by
  intro T r z χ g h
  obtain ⟨bf,c0,c1⟩ := angle_circles T adm.1
  rw [show arctan T.z=t/2 from arctan_tan lo hi] at c0 c1
  have b : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  have step : T.B*r=sin (t/2-I.θ)*cos (t/2-I.θ)-sin (t/2)*cos (t/2) := by
    simpa only [shortArcProduct,sub_zero] using chord I adm
  have F := short_arc_factor c0 c1 (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _) bf step z
    (shortArcIncrement I t/T.B) 0
  have ax : T.B*z=T.A := by unfold z;field_simp
  have w : T.B*(shortArcIncrement I t/T.B+0*z)=shortArcIncrement I t := by field_simp;ring
  rw [ax,w] at F
  rw [show T.θ=I.θ from rfl] at F
  have eqn : physicalNumerator I t=T.B^2*shortArcPolynomial h g χ (shortArcIncrement I t/T.B) 0 z := by
    unfold physicalNumerator shortArcIncrement;rw [dif_pos adm]
    simpa only [shortArcIncrement,dif_pos adm,h,g,χ,shortArcProduct,sub_zero] using F
  rw [eqn];unfold shortArcPolynomial;field_simp [b];ring

/-- Curvature of the actual angular level at a short-arc critical root.
The physical numerator agrees locally with its factored expression, even at
a single endpoint flip. -/
theorem physical_short_arc_curvature (I : Trial) {t : ℝ} (lo : -(π/2)<t/2)
    (hi : t/2<π/2) (heading : sin I.θ≠0) (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I
    let N := fun q => I.slopeLevel (T q).z
    let B := fun q => (T q).B
    let z := fun q => (T q).A/B q
    let r := shortArcR I
    let χ := fun q => (T q).f*(T q).g
    let g := fun q => shortArcProduct 0 q+(T q).f*r q
    let h := fun q => r q^2+1-2*(T q).m+(T q).f^2+χ q+(T q).g^2
    let β := 4*Floquet.E (sqrt (T t).m)/Seam.cellDrift (T t).m
    let ω := (forwardSecondIncrement (T t) adm-β*(T t).residual adm)/B t
    let P := shortArcCubic (T t).m (T t).f (T t).g (r t) (g t) (h t) ω β (z t)
    shortArcProduct 0 t+shortArcProduct I.θ t≠0 → deriv N t=0 →
      deriv (deriv N) t=B t*P/(4*(T t).m*(1-(T t).m)*Floquet.length (sqrt (T t).m)) := by
  intro T N B z r χ g h β ω P nz critical
  obtain ⟨bf,c0,c1⟩ := angle_circles (T t) adm.1
  rw [show arctan (T t).z=t/2 from arctan_tan lo hi] at c0 c1
  have bn : B t≠0 := div_ne_zero adm.1 (T t).h_pos.ne'
  have step := chord I adm
  have sq : (g t)^2=(T t).m*(1-(T t).m)+χ t*h t := by
    have neq : (T t).f-(T t).g≠0 := bf ▸ bn
    have rate : ((T t).f-(T t).g)*r t=sin (t/2-I.θ)*cos (t/2-I.θ)-sin (t/2)*cos (t/2) := by
      rw [bf];simpa only [shortArcProduct,sub_zero] using step
    have S := short_arc_square c0 (cos_sq_add_sin_sq _) c1 (cos_sq_add_sin_sq _) neq rate
    simpa only [g,shortArcProduct,sub_zero] using S
  have value : shortArcIncrement I t=B t*(ω+β*z t) := by
    have L := ((T t).residual_range adm).1.trans ((T t).residual_range adm).2
    have lev : I.slopeLevel (T t).z=(T t).physicalLevel adm := by unfold Trial.slopeLevel;exact dif_pos adm
    unfold shortArcIncrement;rw [dif_pos adm,lev]
    dsimp only [ω,β,z,Trial.physicalLevel,B] at *
    field_simp [bn,L.ne'];ring
  obtain ⟨dz,dB⟩ := short_arc_ratio_rates I lo hi adm
  obtain ⟨dχ,dg,dh⟩ := short_arc_coefficient_rates I lo hi adm
  have dZ := short_arc_critical_increment I lo hi heading adm nz critical
  have R := short_arc_cubic_derivative adm.2.2.2.1.ne' B z g h χ (shortArcIncrement I) (r t)
    (c₀:=(T t).f) (c₁:=(T t).g) rfl rfl sq value dB dz dg dh dχ dZ
  apply short_arc_curvature_transfer I lo hi heading adm P critical
  apply (R.congr_deriv (by change B t^2/(2*(T t).m)*P=B t^2*P/(2*(T t).m);ring)).congr_of_eventuallyEq
  have angles : ∀ᶠ q in 𝓝 t, q/2∈Ioo (-(π/2)) (π/2) :=
    ((continuous_id.div_const (2:ℝ)).continuousAt) (Ioo_mem_nhds lo hi)
  have slope : ContinuousAt (fun q : ℝ => tan (q/2)) t := by
    simp only [tan_eq_sin_div_cos];fun_prop (disch := exact (cos_pos_of_mem_Ioo ⟨lo,hi⟩).ne')
  have domain : ∀ᶠ q in 𝓝 t, (T q).Admissible := slope (I.slopeDomain_open.mem_nhds adm)
  filter_upwards [angles,domain] with q aq dq
  exact short_arc_numerator_identity I aq.1 aq.2 dq

/-- The manuscript formulation: use the rationalized endpoint quotient and
assume the printed quadratic vanishes. -/
theorem short_arc_root_curvature (I : Trial) {t : ℝ} (lo : -(π/2)<t/2)
    (hi : t/2<π/2) (heading : sin I.θ≠0) (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    let N := fun q => I.slopeLevel (angleTrial I q).z
    let q := sin (t/2)*cos (t/2)
    let p := sin (t/2-I.θ)*cos (t/2-I.θ)
    let χ := T.f*T.g
    let r := (T.f+T.g)*(1-2*T.m+T.f^2+T.g^2)/(q+p)
    let g := q+T.f*r
    let h := r^2+1-2*T.m+T.f^2+χ+T.g^2
    let z := T.A/T.B
    let β := 4*Floquet.E (sqrt T.m)/Seam.cellDrift T.m
    let ω := (forwardSecondIncrement T adm-β*T.residual adm)/T.B
    q+p≠0 → shortArcPolynomial h g χ ω β z=0 →
      deriv (deriv N) t=T.B*shortArcCubic T.m T.f T.g r g h ω β z /
        (4*T.m*(1-T.m)*Floquet.length (sqrt T.m)) := by
  intro T N q p χ r g h z β ω nz root
  have crit := ((short_arc_stationary I lo hi heading adm) nz).mpr root
  obtain ⟨bf,c0,c1⟩ := angle_circles T adm.1
  rw [show arctan T.z=t/2 from arctan_tan lo hi] at c0 c1
  rw [show T.θ=I.θ from rfl] at c1
  have ratio := short_arc_ratio c0 c1 (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _) nz
  change (T.f-T.g)*r=p-q at ratio
  rw [bf] at ratio
  have b : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  have rr : r=shortArcR I t := by
    unfold shortArcR;apply (eq_div_iff b).mpr
    simpa only [shortArcProduct,sub_zero,q,p,mul_comm T.B] using ratio
  have nonzero : shortArcProduct 0 t+shortArcProduct I.θ t≠0 := by
    simpa only [shortArcProduct,sub_zero,q,p] using nz
  have result := physical_short_arc_curvature I lo hi heading adm nonzero crit
  simpa only [g,h,q,χ,rr,shortArcProduct,sub_zero] using result

end SE2Inverse.Trial.Chart
