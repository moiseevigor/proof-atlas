import SE2Conjugate.FixedCellPhysical
import SE2Conjugate.BoundaryTailLimits

noncomputable section
namespace SE2Inverse.Boundary
open Real Set Filter JacobiConcrete.Seam
open scoped Topology

/-- The limiting regular part of the elliptic drift, defined without
assuming an evaluation of its endpoint constant. -/
def driftEndpoint := sSup (driftRemainder '' Ioo (0:ℝ) 1)

theorem drift_endpoint_error {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    0≤driftEndpoint-driftRemainder m ∧ driftEndpoint-driftRemainder m≤4*sqrt (1-m) := by
  let S := driftRemainder '' Ioo (0:ℝ) 1
  have bounded : BddAbove S := ⟨|driftRemainder (1/2)|+4,by
    rintro _ ⟨x,hx,rfl⟩;exact (le_abs_self _).trans (drift_remainder_bound hx)⟩
  have mem : driftRemainder m ∈ S := mem_image_of_mem _ hm
  refine ⟨sub_nonneg.mpr (le_csSup bounded mem),sub_le_iff_le_add.mpr ?_⟩
  apply csSup_le ⟨_,mem⟩
  rintro _ ⟨x,hx,rfl⟩
  rcases le_total m x with order|order
  · linarith [(drift_remainder_variation hm hx order).2,sqrt_nonneg (1-x)]
  · linarith [(drift_remainder_variation hx hm order).1,sqrt_nonneg (1-m)]

theorem drift_endpoint_limit : Tendsto driftRemainder (𝓝[<] (1:ℝ)) (𝓝 driftEndpoint) := by
  have root := ((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)) (a:=1)))).sqrt
  have lim : Tendsto (fun m : ℝ => 4*sqrt (1-m)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(4:ℝ))).mul root
  have err : Tendsto (fun m => driftEndpoint-driftRemainder m) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    apply squeeze_zero' _ _ lim
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with m hm using (drift_endpoint_error hm).1
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with m hm using (drift_endpoint_error hm).2
  simpa using (tendsto_const_nhds (x:=driftEndpoint)).sub err
end SE2Inverse.Boundary

namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete.Seam Boundary
open scoped Topology

/-- The fixed-cell exponential equivalent with a common elliptic
prefactor, before evaluating the latter in closed form. -/
theorem fixed_cell_physical_exponent {a b u v c : ℝ} {x : ℝ → ℝ} (n : ℕ)
    (angles : |sin a|<1 ∧ |sin b|<1) (heading : |a-b|<π) (positive : 0<(n:ℝ)+c)
    (arm : ∀ᶠ R in atTop, let T := trial a b R (x R)
      |x R|≤2 ∧ x R≠0 ∧ movingAngle a R (x R)∈Ioo (-(π/2)) (π/2) ∧
      ∃ h : T.Admissible, T.physicalLevel h=n ∧ T.f≠0 ∧ T.g≠0 ∧
        cosineSign T.f=u ∧ cosineSign T.g=v ∧ Trial.tailCoefficient T.f T.g T.θ=c) :
    let T := fun R => trial a b R (x R)
    let C := u*(artanh (sin a)-sin a)-v*(artanh (sin b)-sin b)
    Tendsto (fun R => (1-sqrt (T R).m)/exp (-(R+C)/(2*(n+c)))) atTop (𝓝 (exp (driftEndpoint/2)/2)) := by
  intro T C
  have largeA : Tendsto (fun R => (T R).A) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [arm,eventually_gt_atTop (max 4 (M+1))] with R ar hr
    have rr : 4<R := (le_max_left ..).trans_lt hr
    have e := fixed_cell_longitudinal (b:=b) (by linarith : 2<R) ar.1 ar.2.1 ar.2.2.1
    have one : 4/R≤1 := (div_le_iff₀ (by linarith)).2 (by linarith)
    change M≤(trial a b R (x R)).A
    linarith [(abs_le.mp (e.trans one)).1,(le_max_right 4 (M+1)).trans_lt hr]
  have modlim := fixed_cell_modulus_limit (T:=T) n largeA (arm.mono fun R ar =>
    ⟨ar.2.2.2.choose,ar.2.2.2.choose_spec.1⟩)
  have side : Tendsto (fun R => (T R).m) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨modlim,arm.mono fun R ar => ar.2.2.2.choose.2.2.2.2⟩
  let j := (n:ℝ)+c
  let E := fun R => j*cellDrift (T R).m-R-C
  obtain ⟨K,_,bound⟩ := fixed_cell_physical_drift n angles heading arm
  have Elim : Tendsto E atTop (𝓝 0) := by
    apply squeeze_zero_norm' bound
    simpa using (tendsto_const_nhds.div_atTop (f:=fun _ : ℝ => K) tendsto_id).add
      ((tendsto_const_nhds (x:=K)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub modlim))
  have reg := (drift_endpoint_limit.comp side).div_const 2
  have power := Real.continuous_exp.continuousAt.tendsto.comp (reg.sub (Elim.div_const (2*j)))
  have den := (tendsto_const_nhds (x:=(1:ℝ))).add modlim.sqrt
  have lim := power.div den (by norm_num)
  simp only [zero_div,sub_zero,sqrt_one,one_add_one_eq_two] at lim
  apply lim.congr'
  filter_upwards [arm] with R ar
  have hm : (T R).m∈Ioo (0:ℝ) 1 := ar.2.2.2.choose.2.2.2
  have eq : driftRemainder (T R).m/2-E R/(2*j)=log (1-(T R).m)+(R+C)/(2*j) := by
    dsimp [E,driftRemainder];field_simp [show j≠0 from positive.ne'];ring
  change exp (driftRemainder (T R).m/2-E R/(2*j))/(1+sqrt (T R).m)=(1-sqrt (T R).m)/exp (-(R+C)/(2*j))
  rw [eq,exp_add,exp_log (sub_pos.mpr hm.2),neg_div,exp_neg]
  field_simp [show 1+sqrt (T R).m≠0 by positivity,exp_ne_zero]
  nlinarith [sq_sqrt hm.1.le,congrArg (fun z => z*exp ((R+C)/(2*j))) (sq_sqrt hm.1.le)]
end SE2Inverse.RayProfile
