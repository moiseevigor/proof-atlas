import SE2Conjugate.MaxwellJoin
import SE2Conjugate.SeamCellCount

noncomputable section
namespace JacobiConcrete
open Set Real

private theorem cusp_long_mono {s : ℝ} (hs : 0 < s) (n : ℕ) :
    StrictMonoOn (Seam.longRadius n s) (Ioo (s^2) 1) := by
  intro a ha b hb ab
  have rt {x : ℝ} (hx : x ∈ Ioo (s^2) 1) : sqrt x ∈ Ioo s 1 := by
    refine ⟨?_,by simpa using sqrt_lt_sqrt ((sq_nonneg s).trans hx.1.le) hx.2⟩
    nlinarith [sq_sqrt ((sq_nonneg s).trans hx.1.le),hx.1,sqrt_nonneg x]
  have lt := Seam.long_increasing hs n (rt ha) (rt hb)
    (sqrt_lt_sqrt ((sq_nonneg s).trans ha.1.le) ab)
  simpa only [Seam.longRadius,Seam.cellDrift,sq_sqrt ((sq_nonneg s).trans ha.1.le),
    sq_sqrt ((sq_nonneg s).trans hb.1.le)] using lt

/-- All off-seam sources in a cell lie strictly above the cusp modulus.
A radius cutoff enforces any prescribed upper modulus bound. -/
theorem cusp_off_modulus_window (n : ℕ) {α R r : ℝ} (ha : α ∈ Ioo 0 (π/2))
    (hr : 0 < R) (bound : r ∈ Ioo (maxwellTransition n α) 1)
    (cap : R < maxwellRayRadius n α r) :
    ∀ z ∈ maxwellRaySources n α R, z.1 ∈ Ioo (maxwellTransition n α) r := by
  rintro ⟨k,τ⟩ mem
  have hk := mem.choose
  obtain ⟨hκ,w⟩ := maxwell_transition_spec n ha
  have H := (maxwell_source_iff n ha hr hk).mp mem
  exact ⟨((maxwell_weight_strictMono n).lt_iff_lt hκ hk).mp (w ▸ H.2.1),
    ((maxwell_radius_strictMono n α).lt_iff_lt hk ⟨hκ.1.trans bound.1,bound.2⟩).mp
      (H.2.2.trans_lt cap)⟩

/-- Count the long seam modulus and the nonzero-transverse midpoint sources
in an arbitrary interior modulus window around the long cusp. -/
theorem cusp_branch_window_count (n : ℕ) {α l r : ℝ} (ha : α ∈ Ioo 0 (π/2))
    (hl : sin α < l) (hlκ : l < maxwellTransition n α)
    (hκr : maxwellTransition n α < r) (hr : r < 1) :
    ∀ᶠ R in nhds (maxwellTransitionRadius n α),
      {m ∈ Ioo (l^2) (r^2) | Seam.longRadius n (sin α) m = R}.encard +
      {z ∈ maxwellRaySources n α R | z.1 ∈ Ioo l r}.encard =
        if R ≤ maxwellTransitionRadius n α then 1 else 3 := by
  let s := sin α
  let κ := maxwellTransition n α
  let C := maxwellTransitionRadius n α
  let L := Seam.longRadius n s
  have sp : 0 < s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sl : s < 1 := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2).trans_eq sin_pi_div_two
  obtain ⟨hk,weight⟩ := maxwell_transition_spec n ha
  have cval : C = L (κ^2) := maxwell_threshold_long n ha hk weight
  have lp : 0 < l := sp.trans hl
  have hp : 0 < r := hk.1.trans hκr
  have dl : l^2 ∈ Ioo (s^2) 1 := by constructor <;> nlinarith [hl,hlκ,hk.2,sp,lp]
  have dr : r^2 ∈ Ioo (s^2) 1 := by constructor <;> nlinarith [hl,hlκ,hκr,sp,hp,hr]
  have dc := (maxwell_long_equation n ha).1
  have mono := cusp_long_mono sp n
  have low : L (l^2) < C := cval ▸ mono dl dc (by nlinarith [hlκ,lp,hk.1])
  have high : C < L (r^2) := cval ▸ mono dc dr (by nlinarith [hκr,hp,hk.1])
  have upper : C < maxwellRayRadius n α r := maxwell_radius_strictMono n α hk ⟨hp,hr⟩ hκr
  have join : Seam.joinRadius n s < L (l^2) := (Seam.long_range sp sl n).mapsTo dl
  have cp : 0 < C := by
    have H := maxwell_transition_lower n ha
    have e := (full s sp sl).E_lt_K
    rw [full_E,full_K] at e
    have len : 0 < Floquet.length s := mul_pos (by norm_num) (sub_pos.mpr e)
    exact lt_trans (mul_pos (by positivity) len) H
  filter_upwards [Ioi_mem_nhds low,Iio_mem_nhds high,Iio_mem_nhds upper,Ioi_mem_nhds cp] with R lo hi cap pos
  obtain ⟨m,hm,eq⟩ := (Seam.long_range sp sl n).surjOn (join.trans lo)
  have interval : m ∈ Ioo (l^2) (r^2) := ⟨(mono.lt_iff_lt dl hm).mp (lo.trans_eq eq.symm),
    (mono.lt_iff_lt hm dr).mp (eq.trans_lt hi)⟩
  have one : {x ∈ Ioo (l^2) (r^2) | L x = R} = {m} := by
    ext x
    constructor
    · intro hx
      exact mono.injOn ⟨dl.1.trans hx.1.1,hx.1.2.trans dr.2⟩ hm (hx.2.trans eq.symm)
    · rintro rfl
      exact ⟨interval,eq⟩
  have off : {z ∈ maxwellRaySources n α R | z.1 ∈ Ioo l r} = maxwellRaySources n α R := by
    ext z
    refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
    have band := cusp_off_modulus_window n ha pos ⟨hκr,hr⟩ cap z h
    exact ⟨hlκ.trans band.1,band.2⟩
  rw [off,one,encard_singleton,maxwell_ray_cell_count n ha pos hk weight]
  change 1 + (if C < R then 2 else 0) = if R ≤ C then 1 else 3
  by_cases side : C < R
  · rw [if_pos side,if_neg side.not_ge]; rfl
  · rw [if_neg side,if_pos (le_of_not_gt side),add_zero]

/-- In the actual period of a ray source, a radius at or below the
Maxwell transition forces the transverse coordinate to vanish. -/
theorem ray_below_cusp_transverse_zero {α R k τ p σ : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hs : σ^2=1) (ha : α∈Ioo 0 (π/2)) (hr : 0<R) (hp : 0<p)
    (phase : τ∈Ico 0 (4*K k)) :
    let J := core k hk.1 hk.2
    let F := J.toJacobiFull
    let n := ⌊p/(2*K k)⌋₊
    R ≤ maxwellTransitionRadius n α →
    F.endpointTheta (τ-p) (2*k*p) = 2*α →
    F.endpointX σ (τ-p) (2*k*p) = R*sin α →
    F.endpointY σ (τ-p) (2*k*p) = -(R*cos α) → J.transverse (τ-p) (2*k*p) = 0 := by
  intro J F n below heading x y
  by_contra off
  have source := (ray_source_exhaustion hk hs ha hr hp phase heading off x y).2.2
  obtain ⟨hκ,w⟩ := maxwell_transition_spec n ha
  have card := maxwell_ray_cell_count n ha hr hκ w
  unfold maxwellTransitionRadius at below
  rw [if_neg (not_lt.mpr below)] at card
  exact encard_ne_zero_of_mem source card

/-- The gap between the short minimum and the Maxwell transition excludes
every nonzero-transverse midpoint source in that period for nearby radii. -/
theorem short_minimum_off_exclusion {n : ℕ} (hn : 0 < n) {α : ℝ} (ha : α ∈ Ioo 0 (π/2)) :
    ∀ᶠ R in nhds (Seam.threshold n (sin α)), 0 < R → maxwellRaySources n α R = ∅ := by
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sl := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2).trans_eq sin_pi_div_two
  obtain ⟨c,hc,min,thr⟩ := Seam.threshold_attained sp sl hn
  have gap := (Seam.minimum_below_join sp sl hn hc min).trans (maxwell_transition_lower n ha)
  rw [← thr] at gap
  obtain ⟨hk,weight⟩ := maxwell_transition_spec n ha
  filter_upwards [Iio_mem_nhds gap] with R below
  intro pos
  have count := maxwell_ray_cell_count n ha pos hk weight
  change R < maxwellRayRadius n α (maxwellTransition n α) at below
  rw [if_neg below.not_gt] at count
  exact encard_eq_zero.mp count

end JacobiConcrete
