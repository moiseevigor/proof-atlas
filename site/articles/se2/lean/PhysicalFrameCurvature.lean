import SE2Conjugate.PhysicalFrameLevel
import SE2Conjugate.RotatingLevelDegree

noncomputable section
namespace SE2Inverse.Trial.Frame
open Real Set Filter RotatingLevel
open scoped Topology

/-- A fixed Cartesian target under a change of half-angle. -/
theorem fixed_target (θ a b v h : ℝ) :
    trial θ (along a b h) (point v a b h) =
      {trial θ a (v,b) with z := tan (v+h/2)} := by
  let e := sin_sq_add_cos_sq (h/2)
  unfold trial point along across
  simp only [sin_add,cos_add]
  congr 1
  · linear_combination (a*sin v+b*cos v)*e
  · linear_combination (b*sin v-a*cos v)*e

/-- On the physical principal chart the same four coefficients give the
exact scaled fixed-target curvature at every admissible displacement. -/
theorem physical_curvature_cubic {θ b v t : ℝ} (ht : t≠0)
    (hv : v∈Ioo (-(π/2)) (π/2)) (refAd : (trial θ 1 (v,b)).Admissible) :
    ∃ c₀ c₁ c₂ c₃ : ℝ, ∀ a : ℝ, (trial θ (a/t) (v,b)).Admissible →
      t^3 * deriv (deriv (fun h => (trial θ (a/t) (v,b)).slopeLevel (tan (v+h/2)))) 0 =
        c₀+c₁*a+c₂*a^2+c₃*a^3 := by
  let f := fun q => level θ 2 q-level θ 1 q
  let g := fun q => level θ 1 q-f q
  obtain ⟨sf,sg,_⟩ := affine_representation hv refAd
  obtain ⟨c₀,c₁,c₂,c₃,H⟩ := scaled_curvature_cubic f g v b sf sg ht
  refine ⟨c₀,c₁,c₂,c₃,?_⟩
  intro a ha
  let A := a/t
  let I := trial θ A (v,b)
  have angle : ContinuousAt (fun h : ℝ => v+h/2) 0 := by fun_prop
  have iv : ∀ᶠ h : ℝ in 𝓝 0, v+h/2∈Ioo (-(π/2)) (π/2) :=
    angle (by simpa using Ioo_mem_nhds hv.1 hv.2)
  have ct : ContinuousAt (fun h : ℝ => tan (v+h/2)) 0 := by
    have nz : cos (v+(0:ℝ)/2) ≠ 0 := by simpa using (cos_pos_of_mem_Ioo hv).ne'
    simp only [tan_eq_sin_div_cos]
    fun_prop (disch := exact nz)
  have central : tan (v+(0:ℝ)/2)∈I.slopeDomain := by simpa [slopeDomain,I,A,trial] using ha
  have ad := ct (I.slopeDomain_open.mem_nhds central)
  have eqn : (fun h => I.slopeLevel (tan (v+h/2))) =ᶠ[𝓝 0]
      fun h => along A b h*f (point v A b h)+g (point v A b h) := by
    filter_upwards [iv,ad] with h vh ah
    have same := fixed_target θ A b v h
    have adm : (trial θ (along A b h) (point v A b h)).Admissible := by rw [same];exact ah
    have E := (affine_representation (p:=point v A b h) vh adm).2.2
    unfold level at E
    rw [same] at E
    exact E
  rw [eqn.deriv.deriv_eq]
  exact H a

end SE2Inverse.Trial.Frame
