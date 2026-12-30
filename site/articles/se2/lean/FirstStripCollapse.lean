import SE2Conjugate.OffSeamBounds

noncomputable section
namespace JacobiConcrete
open Real Set Filter Topology
open scoped Topology

/-- The angular speed of a rotating geodesic has absolute value at most one. -/
theorem rotating_heading_le_time (F : JacobiFull) (ψ : ℝ) {t : ℝ} (ht : 0<t) :
    |F.endpointTheta ψ t| ≤ t := by
  obtain ⟨c,_,vel⟩ := exists_hasDerivAt_eq_slope (F.endpointTheta ψ)
    (fun u => -F.c (F.terminalPhase ψ u)) ht
    (fun u _ => (F.hasDerivAt_endpointTheta ψ u).continuousAt.continuousWithinAt)
    (fun u _ => F.hasDerivAt_endpointTheta ψ u)
  rw [(F.endpoint_at_zero 1 ψ).2.2,sub_zero,sub_zero] at vel
  have speed : |F.c (F.terminalPhase ψ c)| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr
    (by nlinarith only [F.sc (F.terminalPhase ψ c),sq_nonneg (F.s (F.terminalPhase ψ c))])
  have eq := congrArg abs vel
  rw [abs_neg,abs_div,abs_of_pos ht] at eq
  rw [eq] at speed
  simpa using (div_le_iff₀ ht).mp speed

/-- One estimate controls every phase, both spatial signs and the two closed seams. -/
theorem first_strip_small_bound {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (small : k≤1/2)
    (σ ψ p : ℝ) (hs : σ^2=1) (hp : p∈Icc (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1) :
    let t := 2*k*p
    t ≤ 4*π*k ∧ (core k hk.1 hk.2).radius σ ψ t ≤ t ∧ |(full k hk.1 hk.2).endpointTheta ψ t| ≤ t := by
  let F := full k hk.1 hk.2
  have cap := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (a:=(0:ℝ)) (b:=π/2)
    (by positivity) ((weight_continuous k hk.1 hk.2).intervalIntegrable _ _)
    (intervalIntegrable_const (c:=(2:ℝ))) (fun u _ => by
      have rad : (1/2:ℝ)^2 ≤ 1-k^2*sin u^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left (sin_sq_le_one u) (sq_nonneg k),
          mul_nonneg (sub_nonneg.mpr small) (add_nonneg hk.1.le (by norm_num : (0:ℝ)≤1/2))]
      have ds := (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ 1-k^2*sin u^2)).mpr rad
      change 1 / sqrt (1-k^2*sin u^2) ≤ 2
      apply (div_le_iff₀ (by linarith : 0<sqrt (1-k^2*sin u^2))).mpr
      linarith)
  have kp : K k ≤ π := by simpa [K,firstIntegral,intervalIntegral.integral_const] using cap
  have hi : p ≤ 2*K k := hp.2.trans F.p1_le
  have pp := (F.pL_pos 0).trans_le hp.1
  have ht : 0<2*k*p := mul_pos (mul_pos (by norm_num) hk.1) pp
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left (hi.trans (by linarith : 2*K k ≤ 2*π)) hk.1.le],
    rotating_radius_le_time _ σ ψ _ hs ht,rotating_heading_le_time F ψ ht⟩

theorem first_strip_collapses {ε : ℝ} (he : 0<ε) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ (hk : k∈Ioo (0:ℝ) 1) (σ ψ p : ℝ), σ^2=1 →
      p∈Icc (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1 →
      (core k hk.1 hk.2).radius σ ψ (2*k*p)<ε ∧ |(full k hk.1 hk.2).endpointTheta ψ (2*k*p)|<ε := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2),
    Ioo_mem_nhdsGT (div_pos he (by positivity : 0<4*π))] with k near tiny
  intro hk σ ψ p hs hp
  obtain ⟨ht,hr,ha⟩ := first_strip_small_bound hk near.2.le σ ψ p hs hp
  have cap := (lt_div_iff₀ (by positivity : 0<4*π)).mp tiny.2
  exact ⟨by linarith,by linarith⟩
end JacobiConcrete
