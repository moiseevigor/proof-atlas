import SE2Conjugate.MaxwellThreshold
import SE2Conjugate.SeamUpper

noncomputable section
namespace JacobiConcrete
open Set Real Filter Topology

/-- Above the heading threshold the radius tends to infinity at the
separatrix. The first quarter-period already supplies a diverging drift. -/
theorem maxwell_radius_unbounded (n : ℕ) (α : ℝ) :
    Tendsto (maxwellRayRadius n α) (𝓝[<] 1) atTop := by
  have sq : Tendsto (fun k : ℝ => k^2) (𝓝[<] 1) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [Pi.pow_def] using ((continuousAt_id (x := (1:ℝ))).pow 2).continuousWithinAt (s:=Iio 1) |>.tendsto
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk
      exact show k^2<1 by nlinarith [hk.1,hk.2]
  have drift := Seam.drift_upper_limit.comp sq
  apply tendsto_atTop.mpr; intro B
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,drift.eventually_gt_atTop (4*(|B|+2))] with k hk huge
  let J := full k hk.1 hk.2
  let p := J.toJacobiPeriodic.pM n
  let q := J.toJacobiData.q p
  have hK : J.K=K k := full_K ..
  have hE : J.E=Floquet.E k := full_E ..
  change 4*(K (√(k^2))-Floquet.E (√(k^2)))>_ at huge
  rw [sqrt_sq hk.1.le,←hK,←hE] at huge
  have left := (J.toJacobiPeriodic.pM_spec n).1.1
  have kk : J.K≤p := le_of_lt (lt_of_le_of_lt (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) J.K_pos.le]) left)
  have lower := J.toJacobiInit.q_monotone kk
  change J.K-J.eps J.K ≤ q at lower
  have eps : J.eps J.K=J.E := by simpa using J.toJacobiPeriodic.eps_odd 0
  rw [eps] at lower
  have big : |B|+2<q := by linarith
  have sc := maxwell_scale_square n hk
  change (maxwellBranchScale n k)^2=q^2-k^2*J.s p^2 at sc
  have unit : J.s p^2≤1 := by nlinarith [J.sc p,sq_nonneg (J.c p)]
  have w : k^2*J.s p^2≤1 := mul_le_one₀ (by nlinarith [hk.1,hk.2]) (sq_nonneg _) unit
  let r := sqrt (sin α^2+(maxwellBranchScale n k)^2)
  have rs : r^2=sin α^2+(maxwellBranchScale n k)^2 := sq_sqrt (by positivity)
  have bigger : (|B|+2)^2<q^2 := (sq_lt_sq₀ (by positivity) (by linarith [abs_nonneg B])).mpr big
  change B≤2*r
  have ns : 0≤r := sqrt_nonneg _
  have ge : |B|≤r := by
    by_contra! h
    have := (sq_lt_sq₀ ns (abs_nonneg B)).mpr h
    nlinarith [abs_nonneg B,sq_nonneg (sin α)]
  linarith [le_abs_self B]

theorem maxwell_radius_range (n : ℕ) (α : ℝ) {κ : ℝ} (hκ : κ∈Ioo (0:ℝ) 1) :
    BijOn (maxwellRayRadius n α) (Ioo κ 1) (Ioi (maxwellRayRadius n α κ)) := by
  let f := maxwellRayRadius n α
  have hc {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : ContinuousAt f x :=
    continuousAt_const.mul ((continuousAt_const.add ((maxwell_branch_scale_rate n hx).continuousAt.pow 2)).sqrt)
  have mono := maxwell_radius_strictMono n α
  have sub : Ioo κ 1 ⊆ Ioo (0:ℝ) 1 := fun x hx => ⟨hκ.1.trans hx.1,hx.2⟩
  refine ⟨fun x hx => mono hκ (sub hx) hx.1,(mono.mono sub).injOn,?_⟩
  exact isPreconnected_Ioo.intermediate_value_Ioi (le_principal_iff.mpr (Ioo_mem_nhdsGT hκ.2))
    (le_principal_iff.mpr (Ioo_mem_nhdsLT hκ.2)) (fun x hx => (hc (sub hx)).continuousWithinAt)
    (hc hκ).continuousWithinAt.tendsto (maxwell_radius_unbounded n α)

end JacobiConcrete
