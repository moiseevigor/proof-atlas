import SE2Conjugate.FixedCellRate
import SE2Conjugate.RayProfile

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter Asymptotics JacobiConcrete JacobiConcrete.Seam
open scoped Topology

/-- On the bounded transverse chart the longitudinal coordinate is
within four over the radius of the radius itself. -/
theorem fixed_cell_longitudinal {a b R x : ℝ} (large : 2<R) (bound : |x|≤2) (nx : x≠0)
    (pa : movingAngle a R x∈Ioo (-(π/2)) (π/2)) :
    |(trial a b R x).A-R| ≤ 4/R := by
  have rp : 0<R := by linarith
  have inside := bound.trans_lt large
  rw [(ray_trial_coordinates rp inside nx pa).2.1]
  have lt1 : |x/R|<1 := by rw [abs_div,abs_of_pos rp,div_lt_one rp];exact inside
  let u := sqrt (1-(x/R)^2)
  have ss : u^2=1-(x/R)^2 := sq_sqrt (by nlinarith [sq_abs (x/R),mul_pos (sub_pos.mpr lt1) (show 0<1+|x/R| by positivity)])
  have un : 0≤u := sqrt_nonneg _
  have top : u≤1 := by nlinarith [sq_nonneg (x/R)]
  have deficit : 1-u≤(x/R)^2 := by nlinarith [mul_nonneg un (sub_nonneg.mpr top)]
  change |R*u-R|≤4/R
  rw [abs_of_nonpos (by nlinarith [mul_le_mul_of_nonneg_left top rp.le])]
  calc
    _ ≤ R*(x/R)^2 := by linarith [mul_le_mul_of_nonneg_left deficit rp.le]
    _ = x^2/R := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [sq_abs x,mul_nonneg (sub_nonneg.mpr bound) (show 0≤2+|x| by positivity)]) rp.le

/-- A fixed cell cannot remain at a squared modulus bounded away from
one while the longitudinal displacement tends to infinity. -/
theorem fixed_cell_modulus_limit {T : ℝ → Trial} (n : ℕ)
    (along : Tendsto (fun R => (T R).A) atTop atTop)
    (level : ∀ᶠ R in atTop, ∃ h : (T R).Admissible, (T R).physicalLevel h=n) :
    Tendsto (fun R => (T R).m) atTop (𝓝 (1:ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let c := max b (1/2:ℝ)
    have hc : c ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right ..),max_lt hb (by norm_num)⟩
    have mono : StrictMonoOn cellDrift (Ioo (0:ℝ) 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      · exact fun m hm => (drift_derivative hm).continuousAt.continuousWithinAt
      · intro m h
        have hm := interior_subset h
        rw [(drift_derivative hm).deriv]
        have e := completeSecond_ge_one (show sqrt m ∈ Ioo (0:ℝ) 1 from ⟨sqrt_pos.2 hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩)
        exact div_pos (by change 0<2*Floquet.E (sqrt m);linarith) (sub_pos.mpr hm.2)
    filter_upwards [level,along.eventually_gt_atTop ((n+1:ℝ)*cellDrift c)] with R data big
    obtain ⟨h,lev⟩ := data
    obtain ⟨lo,hi⟩ := (T R).residual_range h
    have eq := (div_eq_iff (lo.trans hi).ne').mp lev
    by_contra! contra
    have upper := mono.monotoneOn h.2.2.2 hc (contra.trans (le_max_left ..))
    change (↑n+1)*cellDrift c<(T R).A at big
    nlinarith [mul_le_mul_of_nonneg_left upper (show 0≤(n:ℝ)+1 by positivity)]
  · intro b hb
    filter_upwards [level] with R data
    obtain ⟨h,_⟩ := data
    exact h.2.2.2.2.trans hb

/-- The signed endpoint correction is differentiable at the limiting
modulus and transverse angle, so the two perturbations add linearly. -/
theorem fixed_cell_endpoint_error {a : ℝ} (ha : |sin a|<1) :
    (fun p : ℝ×ℝ => shortIntegral (sin (a-arcsin p.2)) p.1-(artanh (sin a)-sin a))
      =O[𝓝 ((1:ℝ),0)] (fun p => p-((1:ℝ),0)) := by
  let F : ℝ×ℝ → ℝ×ℝ := fun p => (p.1,sin (a-arcsin p.2))
  have da : DifferentiableAt ℝ arcsin 0 := (hasDerivAt_arcsin (by norm_num : (0:ℝ)≠-1) (by norm_num : (0:ℝ)≠1)).differentiableAt
  have inner : DifferentiableAt ℝ (fun p : ℝ×ℝ => arcsin p.2) ((1:ℝ),0) := (show DifferentiableAt ℝ arcsin ((1,0):ℝ×ℝ).2 from da).comp _ differentiableAt_snd
  have smooth : DifferentiableAt ℝ F ((1:ℝ),0) := by
    exact differentiableAt_fst.prodMk ((inner.const_sub a).sin)
  have H : sin a^2<1 := by nlinarith [sq_abs (sin a),mul_pos (sub_pos.mpr ha) (show 0<1+|sin a| by positivity)]
  have base : F (1,0)=(1,sin a) := by simp [F]
  have d := (short_joint_derivative H H).differentiableAt
  rw [←base] at d
  have bound := (d.comp _ smooth).isBigO_sub
  simpa [Function.comp_def,F,signed_short_at_one ha] using bound

/-- The physical numerator estimate on any eventual fixed-cell family
in the bounded ray chart with stabilized signs. The modulus limit is
a conclusion of the fixed-level equation, not an input. -/
theorem fixed_cell_physical_drift {a b u v c : ℝ} {x : ℝ → ℝ} (n : ℕ)
    (angles : |sin a|<1 ∧ |sin b|<1) (heading : |a-b|<π)
    (arm : ∀ᶠ R in atTop, let T := trial a b R (x R)
      |x R|≤2 ∧ x R≠0 ∧ movingAngle a R (x R)∈Ioo (-(π/2)) (π/2) ∧
      ∃ h : T.Admissible, T.physicalLevel h=n ∧ T.f≠0 ∧ T.g≠0 ∧
        cosineSign T.f=u ∧ cosineSign T.g=v ∧ Trial.tailCoefficient T.f T.g T.θ=c) :
    let T := fun R => trial a b R (x R)
    let C := u*(artanh (sin a)-sin a)-v*(artanh (sin b)-sin b)
    ∃ K>0, ∀ᶠ R in atTop, |(n+c)*cellDrift (T R).m-R-C| ≤ K/R+K*(1-(T R).m) := by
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
  have size : Tendsto (fun R => x R/R) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop (f:=fun _ : ℝ => (2:ℝ)) tendsto_id)
    filter_upwards [arm,eventually_gt_atTop (0:ℝ)] with R ar hr
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right ar.1 hr.le
  let p := fun R => ((T R).m,x R/R)
  have lim : Tendsto p atTop (𝓝 (1,0)) := modlim.prodMk_nhds size
  have estimate (s : ℝ) (hs : |sin s|<1) :
      ∃ K>0, ∀ᶠ R in atTop,
        |shortIntegral (sin (movingAngle s R (x R))) (T R).m-(artanh (sin s)-sin s)| ≤
          K*((1-(T R).m)+2/R) := by
    obtain ⟨K,pos,localBound⟩ := (fixed_cell_endpoint_error hs).exists_pos
    refine ⟨K,pos,?_⟩
    filter_upwards [lim.eventually localBound.bound,arm,eventually_gt_atTop (0:ℝ)] with R bound ar rp
    have hm := ar.2.2.2.choose.2.2.2
    change (T R).m ∈ Ioo (0:ℝ) 1 at hm
    change _ ≤ K*‖((T R).m-1,x R/R-0)‖ at bound
    simp only [Prod.norm_mk,Real.norm_eq_abs,sub_zero] at bound
    rw [abs_of_nonpos (by linarith [hm.2] : (T R).m-1≤0),abs_div,abs_of_pos rp] at bound
    apply bound.trans
    apply mul_le_mul_of_nonneg_left _ pos.le
    apply max_le
    · linarith [div_pos (by norm_num : (0:ℝ)<2) rp]
    · linarith [div_le_div_of_nonneg_right ar.1 rp.le,hm.2]
  obtain ⟨Ka,ka,A⟩ := estimate a angles.1
  obtain ⟨Kb,kb,B⟩ := estimate b angles.2
  let Z := |u| *Ka+|v| *Kb
  have zn : 0≤Z := by dsimp [Z];positivity
  refine ⟨4+2*Z,by positivity,?_⟩
  filter_upwards [arm,A,B,eventually_gt_atTop (2:ℝ)] with R ar e₁ e₂ rr
  obtain ⟨bd,nx,pa,h,lev,f,g,F,G,coeff⟩ := ar
  let t := T R
  change t.Admissible at h
  have init : arctan t.z=movingAngle a R (x R) := arctan_tan pa.1 pa.2
  have S : t.z/t.h=sin (movingAngle a R (x R)) := init ▸ (sin_arctan t.z).symm
  have cs : 1/t.h=cos (movingAngle a R (x R)) := init ▸ (cos_arctan t.z).symm
  have term : movingAngle b R (x R)=movingAngle a R (x R)-t.θ := by dsimp [t,T,trial,movingAngle];ring
  have V : t.D/t.h=sin (movingAngle b R (x R)) := by
    rw [term,sin_sub,←S,←cs];unfold Trial.D;ring
  have eq := t.physical_tail_formula h heading f g
  rw [F,G,coeff,lev,S,V] at eq
  have nz := t.residual_range h
  have num := (eq_div_iff (nz.1.trans nz.2).ne').mp (eq_sub_iff_add_eq.mp eq)
  have lon := fixed_cell_longitudinal (b:=b) rr bd nx pa
  let e := fun s => shortIntegral (sin (movingAngle s R (x R))) t.m-(artanh (sin s)-sin s)
  have split : (n+c)*cellDrift t.m-R-C=(t.A-R)+u*e a-v*e b := by dsimp [C,e];linarith
  change |(n+c)*cellDrift t.m-R-C|≤_
  rw [split]
  calc
    _ ≤ |t.A-R|+|u| *|e a|+|v| *|e b| := by
      have sub := abs_sub (t.A-R+u*e a) (v*e b)
      have add := abs_add_le (t.A-R) (u*e a)
      rw [abs_mul] at sub add
      linarith only [sub,add]
    _ ≤ 4/R+Z*((1-t.m)+2/R) := by
      dsimp [Z];rw [add_mul]; linarith [mul_le_mul_of_nonneg_left e₁ (abs_nonneg u),mul_le_mul_of_nonneg_left e₂ (abs_nonneg v)]
    _ ≤ _ := by
      have dm : 0≤1-t.m := sub_nonneg.mpr h.2.2.2.2.le
      change _≤(4+2*Z)/R+(4+2*Z)*(1-t.m)
      calc
        _ = (4+2*Z)/R+Z*(1-t.m) := by ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [zn] : Z≤4+2*Z) dm)
end SE2Inverse.RayProfile
