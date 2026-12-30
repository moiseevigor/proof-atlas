import SE2Conjugate.InversionChartDifferential

open Filter

namespace SE2.InversionChart

/-- At a stationary hit the second derivative of the fixed-target residual
is the level curvature times the length and the squared change of slope. -/
theorem stationary_residual_second {L N z F : ℝ → ℝ} {a n : ℝ}
    (hL : ∀ᶠ t in nhds a, DifferentiableAt ℝ L t)
    (hz : ∀ᶠ t in nhds a, DifferentiableAt ℝ z t)
    (hN : ∀ᶠ t in nhds a, DifferentiableAt ℝ N (z t))
    (hLL : DifferentiableAt ℝ (deriv L) a)
    (hzz : DifferentiableAt ℝ (deriv z) a)
    (hNN : DifferentiableAt ℝ (deriv N) (z a))
    (slope : deriv z a = 1 + z a ^ 2)
    (hit : N (z a) = n) (stationary : deriv N (z a) = 0)
    (reconstruct : F =ᶠ[nhds a] fun t => L t * (N (z t) - n)) :
    HasDerivAt (deriv F) (L a * (1 + z a ^ 2)^2 * deriv (deriv N) (z a)) a := by
  have first : deriv F =ᶠ[nhds a] fun t =>
      deriv L t * (N (z t) - n) + L t * (deriv N (z t) * deriv z t) := by
    refine reconstruct.deriv.trans ?_
    filter_upwards [hL, hz, hN] with t hl hz' hn
    exact (hl.hasDerivAt.mul ((hn.hasDerivAt.comp t hz'.hasDerivAt).sub_const n)).deriv
  have zd := hz.self_of_nhds.hasDerivAt
  have left := hLL.hasDerivAt.mul ((hN.self_of_nhds.hasDerivAt.comp a zd).sub_const n)
  have right := hL.self_of_nhds.hasDerivAt.mul ((hNN.hasDerivAt.comp a zd).mul hzz.hasDerivAt)
  have second := left.add right
  apply HasDerivAt.congr_of_eventuallyEq _ first
  convert second using 1
  · rfl
  simp only [Pi.mul_apply, Function.comp_apply, hit, stationary, slope]
  ring

/-- Along a fixed target the residual derivative differs from minus the
spatial determinant by the residual times the transverse partial derivative. -/
theorem residual_off_hit {Z : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    {A B : ℝ → ℝ} {a : ℝ} (hZ : HasFDerivAt Z D (a, B a))
    (hA : HasDerivAt A (B a) a) (hB : HasDerivAt B (-A a) a) :
    deriv (fun t => A t - Z (t, B t)) a =
      -(D (1, 0) - B a - Z (a, B a) * D (0, 1)) +
      (A a - Z (a, B a)) * D (0, 1) := by
  have path : HasDerivAt (fun t => (t, B t)) (1, -A a) a :=
    HasDerivAt.prodMk (hasDerivAt_id a) hB
  have comp : HasDerivAt (fun t => Z (t, B t)) (D (1, -A a)) a :=
    hZ.comp_hasDerivAt a path
  have split : ((1, -A a) : ℝ × ℝ) = (1, 0) + (-A a) • (0, 1) := by ext <;> simp
  rw [show deriv (fun t => A t - Z (t, B t)) a = B a - D (1, -A a) from (hA.sub comp).deriv,
      split, map_add, map_smul]
  change B a - (D (1, 0) + -A a * D (0, 1)) = _
  ring

/-- At a stationary hit the derivative of the chart determinant along the
fixed-target curve is minus the second derivative of the residual. -/
theorem stationary_determinant_derivative {Z : ℝ × ℝ → ℝ}
    {D : ℝ → ℝ × ℝ →L[ℝ] ℝ} {A B : ℝ → ℝ} {a : ℝ}
    (hZ : ∀ᶠ t in nhds a, HasFDerivAt Z (D t) (t, B t))
    (hA : ∀ᶠ t in nhds a, HasDerivAt A (B t) t)
    (hB : ∀ᶠ t in nhds a, HasDerivAt B (-A t) t)
    (hD : DifferentiableAt ℝ (fun t => D t (0, 1)) a)
    (hit : A a = Z (a, B a)) :
    let F := fun t => A t - Z (t, B t)
    HasDerivAt F 0 a → DifferentiableAt ℝ (deriv F) a →
    deriv (fun t => D t (1, 0) - B t - Z (t, B t) * D t (0, 1)) a =
      -deriv (deriv F) a := by
  intro F stationary twice
  have eqn : (fun t => D t (1, 0) - B t - Z (t, B t) * D t (0, 1)) =ᶠ[nhds a]
      fun t => F t * D t (0, 1) - deriv F t := by
    filter_upwards [hZ, hA, hB] with t hz ha hb
    have e := residual_off_hit hz ha hb
    change deriv F t = _ at e
    rw [e]
    dsimp only [F]
    ring
  have h := ((stationary.mul hD.hasDerivAt).sub twice.hasDerivAt).deriv
  rw [eqn.deriv_eq]
  change deriv (fun t => F t * D t (0, 1) - deriv F t) a = _ at h
  rw [h, show F a = 0 from sub_eq_zero.mpr hit]
  ring

/-- The signed stationary formula in the inversion chart. All derivatives
of the positive length factor disappear at the stationary integer hit. -/
theorem stationary_chart_rate {Z : ℝ × ℝ → ℝ} {D : ℝ → ℝ × ℝ →L[ℝ] ℝ}
    {A B L N z : ℝ → ℝ} {a n : ℝ}
    (hZ : ∀ᶠ t in nhds a, HasFDerivAt Z (D t) (t, B t))
    (hA : ∀ᶠ t in nhds a, HasDerivAt A (B t) t)
    (hB : ∀ᶠ t in nhds a, HasDerivAt B (-A t) t)
    (hD : DifferentiableAt ℝ (fun t => D t (0, 1)) a)
    (hit : A a = Z (a, B a))
    (hL : ∀ᶠ t in nhds a, DifferentiableAt ℝ L t)
    (hz : ∀ᶠ t in nhds a, DifferentiableAt ℝ z t)
    (hN : ∀ᶠ t in nhds a, DifferentiableAt ℝ N (z t))
    (hLL : DifferentiableAt ℝ (deriv L) a)
    (hzz : DifferentiableAt ℝ (deriv z) a)
    (hNN : DifferentiableAt ℝ (deriv N) (z a))
    (slope : deriv z a = 1 + z a ^ 2)
    (level : N (z a) = n) (stationary : deriv N (z a) = 0)
    (reconstruct : (fun t => A t - Z (t, B t)) =ᶠ[nhds a] fun t => L t * (N (z t) - n)) :
    deriv (fun t => D t (1, 0) - B t - Z (t, B t) * D t (0, 1)) a =
      -(L a * (1 + z a ^ 2)^2 * deriv (deriv N) (z a)) := by
  have curvature := stationary_residual_second hL hz hN hLL hzz hNN slope level stationary reconstruct
  have zd := hz.self_of_nhds.hasDerivAt
  rw [slope] at zd
  have first := (residual_derivative hL.self_of_nhds.hasDerivAt hN.self_of_nhds.hasDerivAt zd level).congr_of_eventuallyEq reconstruct
  rw [stationary, mul_zero] at first
  exact (stationary_determinant_derivative hZ hA hB hD hit first curvature.differentiableAt).trans
    (congrArg Neg.neg curvature.deriv)

/-- The kernel of the two spatial columns in the moving frame at a zero
of their determinant is precisely the line spanned by (1,-Z). -/
theorem stationary_kernel_line {u v B Z : ℝ} (det : u - B - Z * v = 0)
    (s t : ℝ) :
    ((u - B) * s + v * t = 0 ∧ Z * s + t = 0) ↔
      (s,t) = s • ((1,-Z) : ℝ × ℝ) := by
  constructor
  · intro h
    ext <;> simp
    linarith [h.2, mul_comm Z s]
  · intro h
    have ht := congrArg Prod.snd h
    change t = s * -Z at ht
    rw [ht]
    constructor
    · linear_combination s * det
    · ring

/-- At a hit the tangent to the fixed-target curve is the vector (1,-Z).
Hence its observed determinant rate evaluates the chart derivative on that vector. -/
theorem determinant_direction {J Z : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    {A B : ℝ → ℝ} {a : ℝ} (hJ : HasFDerivAt J D (a, B a))
    (hB : HasDerivAt B (-A a) a) (hit : A a = Z (a, B a)) :
    deriv (fun t => J (t, B t)) a = D (1, -Z (a, B a)) := by
  have path : HasDerivAt (fun t => (t, B t)) (1, -A a) a :=
    HasDerivAt.prodMk (hasDerivAt_id a) hB
  have rate : HasDerivAt (fun t => J (t, B t)) (D (1, -A a)) a :=
    hJ.comp_hasDerivAt a path
  simpa only [hit] using rate.deriv

end SE2.InversionChart
