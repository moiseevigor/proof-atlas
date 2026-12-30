import SE2Conjugate.FixedCellEllipticError

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter Asymptotics JacobiConcrete.Seam Boundary
open scoped Topology

/-- The fixed-cell asymptotic formula, including its exact coefficient
and relative inverse-radius error, along every existing admissible arm. -/
theorem fixed_cell_physical_scale {a b u v c : ℝ} {x : ℝ → ℝ} (n : ℕ)
    (angles : |sin a|<1 ∧ |sin b|<1) (heading : |a-b|<π) (positive : 0<(n:ℝ)+c)
    (arm : ∀ᶠ R in atTop, let T := trial a b R (x R)
      |x R|≤2 ∧ x R≠0 ∧ movingAngle a R (x R)∈Ioo (-(π/2)) (π/2) ∧
      ∃ h : T.Admissible, T.physicalLevel h=n ∧ T.f≠0 ∧ T.g≠0 ∧
        cosineSign T.f=u ∧ cosineSign T.g=v ∧ Trial.tailCoefficient T.f T.g T.θ=c) :
    let T := fun R => trial a b R (x R)
    let C := u*(artanh (sin a)-sin a)-v*(artanh (sin b)-sin b)
    (fun R => (1-sqrt (T R).m)/(8*exp (-2)*exp (-(R+C)/(2*(n+c))))-1) =O[atTop] (fun R => R⁻¹) := by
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
  obtain ⟨A,ap,along⟩ := fixed_cell_physical_drift n angles heading arm
  obtain ⟨B,bp,ell⟩ := drift_endpoint_log_error
  apply Trial.fixed_cell_inverse_radius (k:=fun R => sqrt (T R).m) positive ap.le (le_max_right A B |>.trans' bp.le)
  filter_upwards [arm,along,side.eventually ell] with R ar lon sharp
  have hm : (T R).m∈Ioo (0:ℝ) 1 := ar.2.2.2.choose.2.2.2
  rw [sq_sqrt hm.1.le]
  refine ⟨⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩,?_,?_⟩
  · exact lon.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left A B) (sub_pos.mpr hm.2).le))
  · exact sharp.trans (mul_le_mul_of_nonneg_right (le_max_right A B) (mul_nonneg (sub_pos.mpr hm.2).le (abs_nonneg _)))
end SE2Inverse.RayProfile
