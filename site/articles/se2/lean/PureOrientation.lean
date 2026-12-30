import Mathlib.Data.Real.Sign
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

noncomputable section
namespace SE2Inverse.PureOrientation
open Set Real
open scoped Topology

/-- Pairing the spatial velocity with the conserved spatial momentum
produces the square of the translation control. -/
theorem projection_rate (a b : ℝ) (x y θ u : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (u t * cos (θ t)) t)
    (hy : HasDerivAt y (u t * sin (θ t)) t)
    (hu : u t = a*cos (θ t) + b*sin (θ t)) :
    HasDerivAt (fun z => a*x z+b*y z) ((u t)^2) t := by
  apply ((hx.const_mul a).add (hy.const_mul b)).congr_deriv
  rw [hu]; ring

/-- A spatial return on a positive time interval forces the control to
vanish throughout that closed interval, including both endpoints. -/
theorem return_control_zero {T : ℝ} (hT : 0 < T) (a b : ℝ) (x y θ u : ℝ → ℝ)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (u t * cos (θ t)) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (u t * sin (θ t)) t)
    (hu : ∀ t ∈ Icc 0 T, u t = a*cos (θ t)+b*sin (θ t))
    (hθ : ContinuousOn θ (Icc 0 T)) (rx : x T=x 0) (ry : y T=y 0) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  let f := fun z => a*x z+b*y z
  have H (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt f ((u t)^2) t :=
    projection_rate a b x y θ u t (hx t ht) (hy t ht) (hu t ht)
  have mono : MonotoneOn f (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (fun t ht => (H t ht).continuousAt.continuousWithinAt)
    · exact fun t ht => (H t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(H t (interior_subset ht)).deriv]; exact sq_nonneg _
  have level : EqOn f (fun _ => f 0) (Icc 0 T) := by
    intro t ht
    have same : f T = f 0 := by simp [f,rx,ry]
    exact le_antisymm ((mono ht (right_mem_Icc.mpr hT.le) ht.2).trans_eq same)
      (mono (left_mem_Icc.mpr hT.le) ht ht.1)
  have inside : EqOn u (fun _ => 0) (Ioo 0 T) := by
    intro t ht
    have he : f =ᶠ[𝓝 t] (fun _ => f 0) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) (fun z hz => level (Ioo_subset_Icc_self hz))
    have Z := ((H t (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t (f 0))
    exact (sq_eq_zero_iff).mp Z
  have cu : ContinuousOn u (Icc 0 T) :=
    ((continuousOn_const.mul (continuous_cos.comp_continuousOn hθ)).add
      (continuousOn_const.mul (continuous_sin.comp_continuousOn hθ))).congr hu
  rw [← closure_Ioo hT.ne] at cu ⊢
  exact inside.of_subset_closure cu continuousOn_const subset_closure (Subset.rfl)

/-- For a unit-energy Hamiltonian trajectory, a return to the same spatial
point forces both conserved spatial momenta to vanish. -/
theorem return_spatial_momenta_zero {T : ℝ} (hT : 0 < T) (a b : ℝ) (x y θ u ω : ℝ → ℝ)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (u t * cos (θ t)) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (u t * sin (θ t)) t)
    (hu : ∀ t ∈ Icc 0 T, u t = a*cos (θ t)+b*sin (θ t))
    (hθ : ∀ t ∈ Icc 0 T, HasDerivAt θ (ω t) t)
    (energy : ∀ t ∈ Icc 0 T, (ω t)^2+(u t)^2=1)
    (rx : x T=x 0) (ry : y T=y 0) : a = 0 ∧ b = 0 := by
  have zero := return_control_zero hT a b x y θ u hx hy hu
    (fun z hz => (hθ z hz).continuousAt.continuousWithinAt) rx ry
  let t := T/2
  have ht : t ∈ Ioo 0 T := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have hc := Ioo_subset_Icc_self ht
  have along := (hu t hc).symm.trans (zero t hc)
  have he : (fun z => a*cos (θ z)+b*sin (θ z)) =ᶠ[𝓝 t] (fun _ => 0) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun z hz =>
      (hu z (Ioo_subset_Icc_self hz)).symm.trans (zero z (Ioo_subset_Icc_self hz))
  have der := (((hθ t hc).cos.const_mul a).add ((hθ t hc).sin.const_mul b))
  have slope := (der.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t 0)
  have unit := energy t hc
  rw [zero t hc] at unit
  have wn : ω t ≠ 0 := by intro h; simp [h] at unit
  have across : -a*sin (θ t)+b*cos (θ t)=0 := by
    apply (mul_eq_zero.mp (_ : (-a*sin (θ t)+b*cos (θ t))*ω t=0)).resolve_right wn
    linear_combination slope
  have trig := sin_sq_add_cos_sq (θ t)
  constructor
  · linear_combination cos (θ t)*along - sin (θ t)*across - a*trig
  · linear_combination sin (θ t)*along + cos (θ t)*across - b*trig

theorem return_rotation_lift {T : ℝ} (hT : 0 < T) (a b : ℝ) (x y θ u ω : ℝ → ℝ)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (u t * cos (θ t)) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (u t * sin (θ t)) t)
    (hu : ∀ t ∈ Icc 0 T, u t = a*cos (θ t)+b*sin (θ t))
    (hθ : ∀ t ∈ Icc 0 T, HasDerivAt θ (ω t) t)
    (energy : ∀ t ∈ Icc 0 T, (ω t)^2+(u t)^2=1)
    (hω : ∀ t ∈ Icc 0 T, HasDerivAt ω (u t*(a*sin (θ t)-b*cos (θ t))) t)
    (rx : x T=x 0) (ry : y T=y 0) :
    (ω 0 = 1 ∨ ω 0 = -1) ∧ (∀ t ∈ Icc 0 T, θ t = θ 0 + ω 0*t) ∧
      |θ T-θ 0| = T := by
  obtain ⟨rfl,rfl⟩ := return_spatial_momenta_zero hT a b x y θ u ω hx hy hu hθ energy rx ry
  have rest (t : ℝ) (ht : t ∈ Icc 0 T) : u t = 0 := by simpa using hu t ht
  have acc (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt ω 0 t := by simpa using hω t ht
  have speed := constant_of_has_deriv_right_zero
    (fun t ht => (acc t ht).continuousAt.continuousWithinAt)
    (fun t ht => (acc t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
  have E := energy 0 (left_mem_Icc.mpr hT.le)
  rw [rest 0 (left_mem_Icc.mpr hT.le)] at E
  have sign : ω 0 = 1 ∨ ω 0 = -1 := by
    have H : (ω 0-1)*(ω 0+1)=0 := by nlinarith
    rcases mul_eq_zero.mp H with h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have lift : ∀ t ∈ Icc 0 T, θ t = θ 0 + ω 0*t := by
    apply eq_of_has_deriv_right_eq (f' := fun _ => ω 0)
    · intro t ht
      have hc := mem_Icc_of_Ico ht
      simpa only [speed t hc] using (hθ t hc).hasDerivWithinAt (s := Ici t)
    · intro t _
      simpa using (((hasDerivAt_id' t).const_mul (ω 0)).const_add (θ 0)).hasDerivWithinAt (s := Ici t)
    · exact fun t ht => (hθ t ht).continuousAt.continuousWithinAt
    · exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    · simp
  refine ⟨sign,lift,?_⟩
  rw [lift T (right_mem_Icc.mpr hT.le)]
  rcases sign with h|h <;> simp [h,abs_of_pos hT]

/-- The nonzero lifted displacement determines both the positive flight time
and the paper's rotation sign. This applies to every winding lift. -/
theorem lift_time_sign (Θ T σ : ℝ) (hT : 0<T) :
    (σ^2=1 ∧ Θ = -σ*T) ↔ Θ ≠ 0 ∧ T = |Θ| ∧ σ = -Real.sign Θ := by
  constructor
  · rintro ⟨hs,rfl⟩
    have H : (σ-1)*(σ+1)=0 := by nlinarith
    rcases mul_eq_zero.mp H with h|h
    · have eq : σ=1 := by linarith
      simp [eq,abs_of_pos hT,Real.sign_of_neg (neg_neg_of_pos hT),hT.ne']
    · have eq : σ= -1 := by linarith
      simp [eq,abs_of_pos hT,Real.sign_of_pos hT,hT.ne']
  · rintro ⟨hn,rfl,rfl⟩
    rcases lt_or_gt_of_ne hn with h|h
    · simp [Real.sign_of_neg h,abs_of_neg h]
    · simp [Real.sign_of_pos h,abs_of_pos h]

theorem rotation_determinant_positive {T : ℝ} (hT : 0<T) :
    0 < (T^2-sin T^2)/16 := by
  exact div_pos (sub_pos.mpr (sin_sq_lt_sq hT.ne')) (by norm_num)

end SE2Inverse.PureOrientation
