import SE2Conjugate.ShortArcAmplitude

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set Filter JacobiConcrete
open scoped Topology

/-- The incomplete increment and the complete periods on the physical chart. -/
def shortArcIncrement (I : Trial) (q : ℝ) : ℝ := by
  classical
  let T := angleTrial I q
  exact if h : T.Admissible then forwardSecondIncrement T h +
    4*I.slopeLevel T.z*Floquet.E (sqrt T.m) else 0

/-- At a stationary level, the modulus contributions from the incomplete
arc and the complete periods add to the longitudinal displacement. -/
theorem physical_short_arc_increment_rate (I : Trial) {t : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I
    let m := fun q => (T q).m
    let N := fun q => I.slopeLevel (T q).z
    let z := (T t).A/(T t).B
    let r := shortArcR I t
    let g := shortArcProduct 0 t+(T t).f*r
    let h := r^2+1-2*m t+(T t).f^2+(T t).f*(T t).g+(T t).g^2
    deriv N t=0 → HasDerivAt (shortArcIncrement I)
      ((-(T t).B*(h+m t+g*z)-(T t).A*deriv m t)/(2*m t)) t := by
  intro T m N z r g h crit
  let k := sqrt (m t)
  have hk := (T t).modulus_mem adm
  have hm := adm.2.2.2
  have zD : DifferentiableAt ℝ (fun q => (T q).z) t := by
    change DifferentiableAt ℝ (fun q : ℝ => tan (q/2)) t
    simp only [tan_eq_sin_div_cos];fun_prop (disch := exact (cos_pos_of_mem_Ioo ⟨low,high⟩).ne')
  have C : DifferentiableAt ℝ (fun q => (T q).C) t := by
    change DifferentiableAt ℝ (fun q => I.x+I.y*(T q).z) t;fun_prop
  have D : DifferentiableAt ℝ (fun q => (T q).D) t := by
    change DifferentiableAt ℝ (fun q => (T q).z*cos I.θ-sin I.θ) t;fun_prop
  have den : 2*(T t).C≠0 := mul_ne_zero (by norm_num) adm.1
  have M : DifferentiableAt ℝ m t := by unfold m Trial.m;fun_prop (disch := first | exact den | positivity)
  have dn : HasDerivAt N 0 t := crit ▸ ((canonical_level_smooth I low high adm).differentiableAt (by decide)).hasDerivAt
  have E := (hasDerivAt_completeSecond k hk.1 hk.2).comp t (M.hasDerivAt.sqrt hm.1.ne')
  have EC : HasDerivAt (fun q => 4*Floquet.E (sqrt (m q)))
      (-Floquet.length k*deriv m t/(2*m t)) t := by
    apply (E.const_mul 4).congr_deriv
    change 4*((Floquet.E k-K k)/k*(deriv m t/(2*k)))=_
    unfold Floquet.length
    rw [show m t=k^2 from (sq_sqrt hm.1.le).symm]
    field_simp [show k≠0 from hk.1.ne'];ring
  obtain ⟨u,v,du,dv,lifts,endpoint⟩ := physical_short_arc_amplitude_rate I low high adm
  have inc := short_arc_second_increment_rate (m:=m) (t:=t) hm M.hasDerivAt
    (du.differentiableAt (by decide)).hasDerivAt (dv.differentiableAt (by decide)).hasDerivAt
  have domain : ∀ᶠ q in 𝓝 t, (T q).Admissible :=
    zD.continuousAt (I.slopeDomain_open.mem_nhds adm)
  obtain ⟨gap,su,cu,sv,cv⟩ := lifts.self_of_nhds
  have residual := (T t).residual_of_lifts adm gap su cu sv cv
  have L := ((T t).residual_range adm).1.trans ((T t).residual_range adm).2
  have level : N t=(T t).physicalLevel adm := by unfold N Trial.slopeLevel;exact dif_pos adm
  have position : shortPrimitive (m t) (v t)-shortPrimitive (m t) (u t)+
      Floquet.length k*N t=(T t).A := by
    change arcDisplacement k (u t) (v t)+_=_
    rw [←residual,level];unfold Trial.physicalLevel Seam.cellDrift
    change _+Floquet.length k*((_-_)/Floquet.length k)=_
    field_simp [show Floquet.length k≠0 from L.ne'];ring
  apply ((inc.add (EC.mul dn)).congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [domain,lifts] with q aq H
    obtain ⟨span,au,bu,av,bv⟩ := H
    unfold shortArcIncrement;rw [dif_pos aq,forward_increment_eq (T q) aq span au bu av bv]
    change _+4*N q*Floquet.E _=_+4*Floquet.E _*N q
    ring
  · dsimp only at endpoint ⊢
    change speed k (v t)*deriv v t-speed k (u t)*deriv u t= -(T t).B*(h+m t+g*z)/(2*m t) at endpoint
    rw [endpoint]
    change _+(-Floquet.length k*deriv m t/(2*m t)*N t+_)=_
    field_simp [show m t≠0 from hm.1.ne']
    linear_combination -(deriv m t)*position

private theorem collect_increment {A B m h g χ w β z : ℝ} (ax : A=B*z)
    (critical : shortArcPolynomial h g χ w β z=0) :
    (-B*(h+m+g*z)-A*(g+χ*z))/(2*m) =
      -B/(2*m)*((g+χ*z)*(w+(β+1)*z)+m) := by
  have shape : h+g*z=(g+χ*z)*(w+β*z) := by
    unfold shortArcPolynomial at critical
    linear_combination critical
  rw [ax,show h+m+g*z=(h+g*z)+m by ring,shape]
  ring

/-- The period-corrected increment rate with the stationary quadratic
eliminated, in the coefficients used by the critical curvature cubic. -/
theorem short_arc_critical_increment (I : Trial) {t : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (heading : sin I.θ≠0) (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    let N := fun q => I.slopeLevel (angleTrial I q).z
    let z := T.A/T.B
    let r := shortArcR I t
    let χ := T.f*T.g
    let g := shortArcProduct 0 t+T.f*r
    let β := 4*Floquet.E (sqrt T.m)/Seam.cellDrift T.m
    let ω := (forwardSecondIncrement T adm-β*T.residual adm)/T.B
    shortArcProduct 0 t+shortArcProduct I.θ t≠0 → deriv N t=0 →
      HasDerivAt (shortArcIncrement I) (-T.B/(2*T.m)*((g+χ*z)*(ω+(β+1)*z)+T.m)) t := by
  intro T N z r χ g β ω nonzero crit
  let h := r^2+1-2*T.m+T.f^2+χ+T.g^2
  have B : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  obtain ⟨bf,c0,c1⟩ := angle_circles T adm.1
  rw [show arctan T.z=t/2 from arctan_tan low high] at c0 c1
  have nz : sin (t/2)*cos (t/2)+sin (t/2-I.θ)*cos (t/2-I.θ)≠0 := by
    simpa only [shortArcProduct,sub_zero] using nonzero
  have ratio := short_arc_ratio c0 c1 (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _) nz
  rw [bf] at ratio
  rw [show T.θ=I.θ from rfl] at ratio
  have rr : (T.f+T.g)*(1-2*T.m+T.f^2+T.g^2)/
      (sin (t/2)*cos (t/2)+sin (t/2-I.θ)*cos (t/2-I.θ))=r := by
    unfold r shortArcR; simp only [shortArcProduct,sub_zero]
    apply (eq_div_iff B).mpr
    simpa only [mul_comm T.B] using ratio
  have poly := ((short_arc_stationary I low high heading adm) nz).mp crit
  rw [rr] at poly
  have eqn : shortArcPolynomial h g χ ω β z=0 := by
    simpa only [h,g,χ,z,β,ω,shortArcProduct,sub_zero] using poly
  have rate := physical_short_arc_increment_rate I low high adm crit
  have md := short_arc_modulus_rate I low high adm
  change deriv (fun v => (angleTrial I v).m) t=g+χ*z at md
  apply rate.congr_deriv
  change (-T.B*(h+T.m+g*z)-T.A*deriv (fun v => (angleTrial I v).m) t)/(2*T.m)=_
  have ax : T.A=T.B*z := by unfold z;field_simp
  rw [md]
  exact collect_increment ax eqn

end SE2Inverse.Trial.Chart
