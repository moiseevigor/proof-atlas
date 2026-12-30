import SE2Conjugate.RayCuspRadiusMoments

noncomputable section
namespace JacobiConcrete
open Real Set Filter Topology

/-- The selected transition approaches zero modulus for every fixed period
as the positive half-heading tends to zero. -/
theorem ray_cusp_transition_limit (n : ℕ) :
    Tendsto (maxwellTransition n) (𝓝[>] 0) (𝓝 0) := by
  have domain := Ioo_mem_nhdsGT (show (0:ℝ) < π/2 by positivity)
  have sw : Tendsto (fun a : ℝ => sin a^2) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.pow_def] using ((continuous_sin.pow 2).continuousAt (x := (0:ℝ))).continuousWithinAt (s:=Ioi 0) |>.tendsto
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [domain] with a ha using hl.trans (maxwell_transition_spec n ha).1.1
  · intro u hu
    let d := min u (1/2:ℝ)
    have hd : d ∈ Ioo (0:ℝ) 1 := ⟨lt_min hu (by norm_num),(min_le_right ..).trans_lt (by norm_num)⟩
    have pos : 0 < maxwellWeight n d := by
      rw [maxwell_weight_formula n hd]
      have h : 0 < 1-d^2 := by nlinarith [hd.1,hd.2]
      exact div_pos (sq_pos_of_pos hd.1) (by positivity)
    filter_upwards [domain,sw.eventually_lt_const pos] with a ha less
    obtain ⟨hk,eq⟩ := maxwell_transition_spec n ha
    exact ((maxwell_weight_strictMono n).lt_iff_lt hk hd).mp (eq.trans_lt less) |>.trans_le (min_le_left ..)

/-- The normalized physical cusp radius tends to (n+1)π along the
heading-selected transition, including the first period n=0. -/
theorem ray_cusp_normalized_radius_limit (n : ℕ) :
    Tendsto (fun a => maxwellTransitionRadius n a / (maxwellTransition n a)^2)
      (𝓝[>] 0) (𝓝 (((n+1:ℕ):ℝ)*π)) := by
  let m := fun a => (maxwellTransition n a)^2
  let b := ((n+1:ℕ):ℝ)*π
  have M : Tendsto m (𝓝[>] 0) (𝓝 0) := by simpa [m,Pi.pow_def] using (ray_cusp_transition_limit n).pow 2
  have domain := Ioo_mem_nhdsGT (show (0:ℝ) < π/2 by positivity)
  have small := M.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  have H : ∀ᶠ a in 𝓝[>] (0:ℝ),
      b+3*b*m a/8-256*b^3*(m a)^3 ≤ maxwellTransitionRadius n a / m a ∧
      maxwellTransitionRadius n a / m a ≤ b+3*b*m a/8+6*b*(m a)^2 := by
    filter_upwards [domain,small] with a ha cap
    have mp : 0 < m a := sq_pos_of_pos (maxwell_transition_spec n ha).1.1
    have E := ray_cusp_radius_moments n ha cap.le
    change maxwellTransitionRadius n a - (b*m a+3*b*(m a)^2/8) ∈ Icc _ _ at E
    constructor
    · apply (le_div_iff₀ mp).mpr; linarith only [E.1]
    · apply (div_le_iff₀ mp).mpr; linarith only [E.2]
  have L := ((tendsto_const_nhds (x:=b)).add ((M.const_mul (3*b)).div_const 8)).sub ((M.pow 3).const_mul (256*b^3))
  have U := ((tendsto_const_nhds (x:=b)).add ((M.const_mul (3*b)).div_const 8)).add ((M.pow 2).const_mul (6*b))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (H.mono fun _ h => h.1) (H.mono fun _ h => h.2)
  · simpa [b,Pi.sub_apply,Pi.add_apply,Pi.pow_apply] using L
  · simpa [b,Pi.add_apply,Pi.pow_apply] using U

end JacobiConcrete
