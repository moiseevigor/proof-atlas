import SE2Conjugate.ShortArcQuadratic

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set Filter JacobiConcrete
open scoped Topology

/-- At fixed target the two displacement components rotate through half the
chart angle. This calculation does not use either endpoint cosine. -/
theorem short_arc_displacement_rates (I : Trial) {t : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2) :
    let T := angleTrial I
    HasDerivAt (fun v => (T v).A) ((T t).B/2) t ∧
    HasDerivAt (fun v => (T v).B) (-(T t).A/2) t := by
  intro T
  have dt := (hasDerivAt_id' t).div_const 2
  have ds := dt.sin
  have dc := dt.cos
  have near : ∀ᶠ v in 𝓝 t, v/2∈Ioo (-(π/2)) (π/2) :=
    ((continuous_id.div_const (2:ℝ)).continuousAt) (Ioo_mem_nhds low high)
  have axes := (angle_trial_coordinates I low high).2.2
  constructor
  · apply (((ds.const_mul I.x).sub (dc.const_mul I.y)).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [near] with v hv;exact (angle_trial_coordinates I hv.1 hv.2).2.2.1
    · dsimp only [T];rw [axes.2];ring
  · apply (((dc.const_mul I.x).add (ds.const_mul I.y)).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [near] with v hv;exact (angle_trial_coordinates I hv.1 hv.2).2.2.2
    · dsimp only [T];rw [axes.1];ring

theorem short_arc_ratio_rates (I : Trial) {t : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2)
    (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I
    let z := fun v => (T v).A/(T v).B
    HasDerivAt z ((1+(z t)^2)/2) t ∧ HasDerivAt (fun v => (T v).B) (-(T t).B*z t/2) t := by
  intro T z
  have B : (T t).B≠0 := div_ne_zero adm.1 (T t).h_pos.ne'
  dsimp only [T] at B
  obtain ⟨dA,dB⟩ := short_arc_displacement_rates I low high
  constructor
  · apply (dA.div dB B).congr_deriv; dsimp only [z,T]; field_simp [B]; ring
  · apply dB.congr_deriv; dsimp only [z,T]; field_simp [B]

def shortArcProduct (offset v : ℝ) := sin (v/2-offset)*cos (v/2-offset)

private theorem product_rate (offset t : ℝ) : HasDerivAt (shortArcProduct offset)
    ((cos (t/2-offset)^2-sin (t/2-offset)^2)/2) t := by
  have d := ((hasDerivAt_id' t).div_const 2).sub_const offset
  apply (d.sin.mul d.cos).congr_deriv;ring

/-- The derivative of the endpoint difference quotient r uses only B in the
denominator, so it remains valid at either single flip. -/
theorem short_arc_endpoint_rate (I : Trial) {t : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2)
    (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I
    let r := fun v => (shortArcProduct I.θ v-shortArcProduct 0 v)/(T v).B
    let z := (T t).A/(T t).B
    HasDerivAt r (-((T t).f+(T t).g)+r t*z/2) t := by
  intro T r z
  have bn : (T t).B≠0 := div_ne_zero adm.1 (T t).h_pos.ne'
  obtain ⟨base,c0,c1⟩ := angle_circles (T t) adm.1
  rw [show arctan (T t).z=t/2 from arctan_tan low high] at c0 c1
  change (T t).g^2+sin (t/2-I.θ)^2=(T t).m at c1
  have dn := (product_rate I.θ t).sub (product_rate 0 t)
  have num : HasDerivAt (fun v => shortArcProduct I.θ v-shortArcProduct 0 v)
      (-((T t).f+(T t).g)*(T t).B) t := by
    apply dn.congr_deriv
    rw [←base,sub_zero]
    linear_combination (cos_sq_add_sin_sq (t/2-I.θ) - cos_sq_add_sin_sq (t/2))/2 + c0-c1
  apply (num.div (short_arc_displacement_rates I low high).2 bn).congr_deriv
  dsimp only [T] at bn
  dsimp only [z,r,T];field_simp [bn];ring

/-- The fixed-target modulus rate in short-arc coordinates. -/
theorem short_arc_modulus_rate (I : Trial) {t : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2)
    (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    let r := (shortArcProduct I.θ t-shortArcProduct 0 t)/T.B
    let g := shortArcProduct 0 t+T.f*r
    deriv (fun v => (angleTrial I v).m) t = g+(T.f*T.g)*(T.A/T.B) := by
  intro T r g
  have bn : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  have h := angle_modulus_rate I low high adm
  change T.B * deriv (fun v => (angleTrial I v).m) t =
    T.A*T.f*T.g+T.f*sin (t/2-I.θ)*cos (t/2-I.θ)-T.g*sin (t/2)*cos (t/2) at h
  have base := (angle_circles T adm.1).1
  simp only [g,r,shortArcProduct,sub_zero]
  generalize hs : sin (t/2-I.θ)=s₁ at h ⊢
  generalize hc : cos (t/2-I.θ)=c₁ at h ⊢
  generalize ha : sin (t/2)=s₀ at h ⊢
  generalize hb : cos (t/2)=c₀ at h ⊢
  field_simp [bn]
  linear_combination h + s₀*c₀*base

end SE2Inverse.Trial.Chart
