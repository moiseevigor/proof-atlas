import SE2Conjugate.RayCuspHeadingScale
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
namespace JacobiConcrete
open Real Set Filter Topology

/-- The leading cusp law in the paper's full heading θ: the radius divided
by θ^(2/3) tends to the positive cube root of the period factor (n+1)π. -/
theorem ray_cusp_leading_law (n : ℕ) :
    Tendsto (fun θ : ℝ => maxwellTransitionRadius n (θ/2)/θ^(2/3:ℝ))
      (𝓝[>] 0) (𝓝 ((((n+1:ℕ):ℝ)*π)^(1/3:ℝ))) := by
  let b := ((n+1:ℕ):ℝ)*π
  have bp : 0 < b := by dsimp [b]; positivity
  have R := ray_cusp_normalized_radius_limit n
  have A := (ray_cusp_normalized_heading_limit n).rpow_const (p:=2/3) (Or.inr (by norm_num))
  have L := R.div A (rpow_pos_of_pos bp _).ne'
  have coeff : b/b^(2/3:ℝ)=b^(1/3:ℝ) := by
    rw [show (1/3:ℝ)=1-2/3 by norm_num,rpow_sub bp,rpow_one]
  have scale : Tendsto (fun a : ℝ => maxwellTransitionRadius n a/(2*a)^(2/3:ℝ)) (𝓝[>] 0) (𝓝 (b^(1/3:ℝ))) := by
    rw [←coeff]
    apply L.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<π/2 by positivity)] with a ha
    let k := maxwellTransition n a
    have kp : 0 < k := (maxwell_transition_spec n ha).1.1
    change (_/k^2)/((2*a)/k^3)^(2/3:ℝ) = _
    have power : (k^3)^(2/3:ℝ)=k^2 := by
      rw [←rpow_natCast k 3,←rpow_mul kp.le]; norm_num
    rw [div_rpow (by linarith [ha.1]) (by positivity) _,power]
    field_simp
  have half : Tendsto (fun θ : ℝ => θ/2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((continuousAt_id (x:=(0:ℝ))).continuousWithinAt (s:=Ioi 0)).tendsto.div_const 2
    · filter_upwards [self_mem_nhdsWithin] with θ (h : 0<θ) using half_pos h
  simpa [b,Function.comp_def,show ∀ x : ℝ, 2*(x/2)=x by intro x; ring] using scale.comp half

end JacobiConcrete
