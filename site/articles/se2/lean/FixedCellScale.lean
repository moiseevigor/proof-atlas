import SE2Conjugate.TailEndpointLimit

noncomputable section
namespace SE2Inverse.Trial
open Real Set Filter JacobiConcrete.Seam
open scoped Topology

/-- At fixed level the growing longitudinal term cancels before passing
to the limit. No upper bound on the radii is required. -/
theorem fixed_cell_drift_offset {X : Type*} {l : Filter X} (T : X → Trial)
    (adm : ∀ x, (T x).Admissible) (R : X → ℝ) (n : ℕ) {s t u v c : ℝ}
    (angles : |s|<1 ∧ |t|<1)
    (along : Tendsto (fun x => (T x).A-R x) l (𝓝 0))
    (initial : Tendsto (fun x => (T x).z/(T x).h) l (𝓝 s))
    (terminal : Tendsto (fun x => (T x).D/(T x).h) l (𝓝 t))
    (modulus : Tendsto (fun x => (T x).m) l (𝓝[<] (1:ℝ)))
    (arm : ∀ᶠ x in l, |(T x).θ|<π ∧ (T x).f≠0 ∧ (T x).g≠0 ∧
      cosineSign (T x).f=u ∧ cosineSign (T x).g=v ∧ tailCoefficient (T x).f (T x).g (T x).θ=c ∧
      (T x).physicalLevel (adm x)=n) :
    Tendsto (fun x => (n+c)*cellDrift (T x).m-R x) l (𝓝 (u*(artanh s-s)-v*(artanh t-t))) := by
  have limit {w : ℝ} (hw : |w|<1) {f : X → ℝ} (hf : Tendsto f l (𝓝 w)) :
      Tendsto (fun x => shortIntegral (f x) (T x).m) l (𝓝 (artanh w-w)) := by
    have H : w^2<1 := by nlinarith [mul_pos (sub_pos.mpr hw) (by linarith [abs_nonneg w] : 0<1+|w|),sq_abs w]
    rw [←signed_short_at_one hw]
    exact (short_joint_derivative H H).continuousAt.tendsto.comp (modulus.mono_right nhdsWithin_le_nhds |>.prodMk_nhds hf)
  have L := (along.add ((tendsto_const_nhds (x:=u)).mul (limit angles.1 initial))).sub
    ((tendsto_const_nhds (x:=v)).mul (limit angles.2 terminal))
  rw [zero_add] at L
  apply L.congr'
  filter_upwards [arm,(drift_upper_limit.comp modulus).eventually_gt_atTop 0] with x hx pos
  obtain ⟨head,f,g,F,G,C,N⟩ := hx
  have eq := (T x).physical_tail_formula (adm x) head f g
  rw [F,G,C,N] at eq
  change 0<cellDrift (T x).m at pos
  have num := (eq_div_iff pos.ne').mp (eq_sub_iff_add_eq.mp eq)
  linarith

/-- Exact error propagation from the two additive drift errors to the
relative modulus scale. This precedes any asymptotic estimate. -/
theorem fixed_cell_scale_identity {k a R C L : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (ha : 0<a) :
    let E := a*L-R-C
    let D := L-(2*log (16/(1-k^2))-4)
    (1-k)/(8*exp (-2)*exp (-(R+C)/(2*a))) =
      2/(1+k)*exp (D/2-E/(2*a)) := by
  intro E D
  have pos : 0<1-k^2 := by nlinarith [mul_pos (sub_pos.mpr hk.2) (show 0<1+k by linarith [hk.1])]
  have h : D/2-E/(2*a)=2+(R+C)/(2*a)-log (16/(1-k^2)) := by
    dsimp [E,D];field_simp;ring
  rw [h,exp_sub,exp_add,exp_log (div_pos (by norm_num) pos),neg_div,exp_neg,exp_neg]
  field_simp [pos.ne',show 1+k≠0 by linarith [hk.1],exp_ne_zero]
  ring

/-- Vanishing additive remainders give the leading fixed-cell equivalent
without requiring a quantitative rate for either remainder. -/
theorem fixed_cell_scale_limit {X : Type*} {l : Filter X} {k R : X → ℝ} {a C : ℝ}
    (ha : 0<a) (domain : ∀ᶠ x in l, k x ∈ Ioo (0:ℝ) 1)
    (modulus : Tendsto k l (𝓝 1))
    (offset : Tendsto (fun x => a*cellDrift (k x^2)-R x-C) l (𝓝 0))
    (elliptic : Tendsto (fun x => cellDrift (k x^2)-(2*log (16/(1-k x^2))-4)) l (𝓝 0)) :
    Tendsto (fun x => (1-k x)/(8*exp (-2)*exp (-(R x+C)/(2*a)))) l (𝓝 1) := by
  have pref := (tendsto_const_nhds (x:=(2:ℝ))).div ((tendsto_const_nhds (x:=(1:ℝ))).add modulus)
    (by norm_num : (1:ℝ)+1≠0)
  have ex := Real.continuous_exp.continuousAt.tendsto.comp ((elliptic.div_const 2).sub (offset.div_const (2*a)))
  have H := pref.mul ex
  norm_num at H
  apply H.congr'
  filter_upwards [domain] with x hx
  exact (fixed_cell_scale_identity (R:=R x) (C:=C) (L:=cellDrift (k x^2)) hx ha).symm
end SE2Inverse.Trial
